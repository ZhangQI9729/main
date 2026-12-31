import Kawasaki.ResponseVector
import Kawasaki.RefreshFourier

/-! Nonconstant real wave expansion and the deterministic linear
relaxation operator, with the actual lattice eigenvalues. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}

abbrev Directions (N : ℕ) := ↥((freqBox N).erase 0) × Bool

def basis (j : Directions N) :=
  wave (index N j.1.val) (if j.2 then 1 else Complex.I)

def expandGrid (f : Grid N → ℝ) (j : Directions N) :=
  if j.2 then (hat f j.1.val).re else (hat f j.1.val).im

def synthesize (N : ℕ) : (Directions N → ℝ) →L[ℝ] (Grid N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v x => ∑ j, basis j x * v j
      map_add' := by intros; ext; simp [mul_add,sum_add_distrib]
      map_smul' := by
        intro r v
        ext
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm r] }

theorem synthesize_apply (v : Directions N → ℝ) (x : Grid N) :
    synthesize N v x = ∑ j, basis j x * v j := rfl

theorem synthesis (hf : ∑ x, f x = 0) : synthesize N (expandGrid f) = f := by
  funext x
  let u (i : Frequency) := (hat f i * mode (index N i) x).re
  have he (i : ↥((freqBox N).erase 0)) :
      (∑ b : Bool, basis (i,b) x * expandGrid f (i,b)) = u i.val := by
    rw [Fintype.sum_bool]
    simp [basis,wave,expandGrid,u,Complex.mul_re]
    ring
  rw [synthesize_apply,Fintype.sum_prod_type]
  simp_rw [he]
  erw [sum_attach ((freqBox N).erase 0) u]
  have h0 : 0 ∈ freqBox N := mem_freqBox.mpr ⟨Nat.zero_le _,Nat.zero_le _⟩
  have hu : u 0 = 0 := by simp [u,hat_zero hf]
  have hfull := sum_erase_add (freqBox N) u h0
  rw [hu,add_zero] at hfull
  rw [hfull]
  simp only [u,← Complex.re_sum,hat_inv,Complex.ofReal_re]

theorem basis_center (j : Directions N) : ∑ x, basis j x = 0 := by
  obtain ⟨hne,hi⟩ := mem_erase.mp j.1.property
  have hn : index N j.1.val ≠ 0 := by
    intro he
    exact hne (index_injective (mem_freqBox.mp hi)
      (by exact ⟨Nat.zero_le _,Nat.zero_le _⟩) (he.trans ((show index N 0 = 0 by simp [index]).symm)))
  simp only [basis,wave,← Complex.re_sum,← mul_sum,mode_sum,if_neg hn,mul_zero,Complex.zero_re]

theorem synthesize_center (v : Directions N → ℝ) : ∑ x, synthesize N v x = 0 := by
  simp only [synthesize_apply]
  rw [sum_comm]
  simp only [← sum_mul,basis_center,zero_mul,sum_const_zero]

def decay (K : Kac (Grid N)) (Q θ : ℝ) (j : Directions N) :=
  K.auxDecay Q θ j.1.val

def Stable (K : Kac (Grid N)) (Q θ : ℝ) :=
  ∀ i ∈ freqBox N, i ≠ 0 → 0 < K.auxDecay Q θ i

theorem Stable.positive (h : Stable K Q θ) (j : Directions N) : 0 < decay K Q θ j :=
  h _ (mem_erase.mp j.1.property).2 (mem_erase.mp j.1.property).1

def relax (K : Kac (Grid N)) (Q θ : ℝ) (y : Grid N → ℝ) (x : Grid N) :=
  Q*(θ*K.apply y x-y x)

theorem relaxation (hk : K.TranslationInvariant) (Q θ : ℝ) (v : Directions N → ℝ) :
    synthesize N (fun j => decay K Q θ j*v j) = -relax K Q θ (synthesize N v) := by
  funext x
  have he : K.apply (synthesize N v) x = ∑ j, (K.apply (basis j) x)*v j := by
    simp only [Kac.apply,synthesize_apply,mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  simp only [Pi.neg_apply,relax,he,synthesize_apply,mul_sum,← sum_sub_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [basis,K.apply_wave hk]
  unfold decay Kac.auxDecay
  ring

end Kawasaki.Auxiliary
