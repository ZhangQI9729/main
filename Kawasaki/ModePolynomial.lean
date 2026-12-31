import Kawasaki.ModeVariance

/-! Conversion between sharp complex projections and normalized real waves. -/
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate NNReal ENNReal
noncomputable section
namespace Kawasaki
variable {D a d ν A M : ℝ} {k : Frequency} {i : RealMode}
namespace RealMode

def flip (i : RealMode) : RealMode := (i.1,!i.2)

theorem flip_flip (i : RealMode) : flip (flip i) = i := by simp [flip]

theorem flip_sum {E : Type} [AddCommMonoid E] (J : ℕ) (F : RealMode → E) :
    (∑ i ∈ cut J, F (flip i)) = ∑ i ∈ cut J, F i := by
  apply Finset.sum_bij (fun i _ => flip i)
  · exact fun i hi => mem_cut.mpr ((mem_cut (i := i)).mp hi)
  · exact fun i _ j _ e => Function.Involutive.injective flip_flip e
  · exact fun i hi => ⟨flip i,mem_cut.mpr ((mem_cut (i := i)).mp hi),flip_flip i⟩
  · exact fun _ _ => rfl

def wave (x : RealMode → ℝ) (v : Torus) (i : RealMode) :=
  assemble 0 x (address i) * charT (address i) v

theorem wave_pair (x : RealMode → ℝ) (v : Torus) (i : RealMode) :
    wave x v i + wave x v (flip i) =
    (↑(x i * value i v) + ↑(x (flip i) * value (flip i) v) : ℂ) := by
  have hp : √2 ≠ 0 := by positivity
  have he : (√2:ℝ)*√2 = 2 := Real.mul_self_sqrt (by norm_num)
  rcases i with ⟨k,b⟩
  cases b <;> apply Complex.ext <;>
    simp [wave,address,flip,assemble_neg,assemble_pos,pairValue,value,torusWave,phase,
      Complex.mul_re,Complex.mul_im] <;> field_simp <;> ring_nf <;>
    simp [Real.sq_sqrt]

theorem wave_sum (J : ℕ) (x : RealMode → ℝ) (v : Torus) :
    ∑ i ∈ cut J, wave x v i = (↑(∑ i ∈ cut J, x i * value i v) : ℂ) := by
  have he := Finset.sum_congr (s₁ := cut J) rfl (fun i _ => wave_pair x v i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,flip_sum J (wave x v),
    flip_sum J (fun i => (↑(x i * value i v) : ℂ)),← Complex.ofReal_sum] at he
  rw [← two_mul,← two_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) he

def series (S : Finset RealMode) (x : RealMode → ℝ) (v : Torus) :=
  ∑ i ∈ S, x i * value i v

theorem series_cont (S : Finset RealMode) (x : RealMode → ℝ) : Continuous (series S x) :=
  continuous_finset_sum _ (fun _ _ => continuous_const.mul (torusWave_cont _ _))

theorem zero_projection (J : ℕ) (x : RealMode → ℝ) (v : Torus) :
    trigSum (disk J) (assemble 0 x) v = (series (cut J) x v : ℂ) := by
  rw [trigSum_eval,← sum_cut _ _ (by simp [assemble_zero])]
  exact wave_sum J x v

theorem assemble_ne {k : Frequency} (hk : k ≠ 0) (z : ℂ) (x : RealMode → ℝ) :
    assemble z x k = assemble 0 x k := by
  rcases (frequency_cases k).resolve_left hk with h|h
  · rw [assemble_pos _ _ ⟨_,h⟩,assemble_pos _ _ ⟨_,h⟩]
  · have e := (assemble_neg z x ⟨_,h⟩).trans (assemble_neg 0 x ⟨_,h⟩).symm
    simpa only [neg_neg] using e

theorem projection (J : ℕ) (M : ℝ) (x : RealMode → ℝ) (v : Torus) :
    trigSum (disk J) (assemble M x) v = (↑(M + series (cut J) x v) : ℂ) := by
  rw [Complex.ofReal_add,← zero_projection,← sub_eq_iff_eq_add,trigSum_eval,trigSum_eval,
    ← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 0 (mem_disk.mpr (by simp))]
  · simp [assemble_zero]
  · exact fun k _ hk => by rw [assemble_ne hk,sub_self]

end RealMode
end Kawasaki
