import Kawasaki.SpatialBond

/-! The nonlinear and quadratic forms and the signed-power comparison.
Convolution in the forcing uses at most half the dissipation. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}

def diss (K : Kac (Grid N)) (Q : ℝ) (p : ℕ) (y : Grid N → ℝ) :=
  Q*bond K (y^(p-1)) y

def total (K : Kac (Grid N)) (Q : ℝ) (p : ℕ) (y : Grid N → ℝ) :=
  1 + diss K Q p y + momentGrid y (p+2)

theorem diss_nonneg (K : Kac (Grid N)) (hQ : 0 < Q)
    (hp : Even p) (hp' : 2 ≤ p) (y : Grid N → ℝ) :
    0 ≤ diss K Q p y := by
  apply mul_nonneg hQ.le
  have he := edges_mono K (fun i j => power_coercive hp hp' (y i) (y j))
  have hb := bond_identity K (y^(p-1)) y
  simp only [Pi.pow_apply] at hb
  rw [edges_left,av_const,hb] at he
  linarith

theorem total_one (K : Kac (Grid N)) (hQ : 0 < Q) (hp : Even p) (hp' : 2 ≤ p)
    (y : Grid N → ℝ) : 1 ≤ total K Q p y := by
  unfold total
  linarith [diss_nonneg K hQ hp hp' y,moment_nonneg y (p+2)]

theorem total_cont (K : Kac (Grid N)) (Q : ℝ) (p : ℕ) :
    Continuous (total K Q p) := by
  unfold total diss bond momentGrid av Kac.apply
  fun_prop

theorem signed_bond (K : Kac (Grid N)) (hQ : 0 < Q) (n : ℕ) (y : Grid N → ℝ) :
    Q * bond K (signedPower n ∘ y) (signedPower n ∘ y) ≤
      2*(n+1:ℝ)^2*diss K Q (2*n+2) y := by
  have he := edges_mono K fun i j => signed_square n (y i) (y j)
  have h1 := bond_identity K (signedPower n ∘ y) (signedPower n ∘ y)
  have h2 := bond_identity K (y^(2*n+1)) y
  simp only [Function.comp_apply,← sq] at h1
  simp only [Pi.pow_apply] at h2
  rw [h1,edges_scale,h2] at he
  rw [diss,show 2*n+2-1 = 2*n+1 by omega]
  linarith [mul_le_mul_of_nonneg_left he hQ.le]

theorem bond_error (K : Kac (Grid N)) (hQ : 0 < Q) (hp : Even p) (hp' : 2 ≤ p)
    (ht : 0 ≤ T) (hy : ∀ i, |y i| ≤ T) (hf : ∀ i, |f i| ≤ R) :
    |bond K (y^(p-1)) f| ≤ diss K Q p y/2 + ((p:ℝ)*T^(p-2))*R^2/Q := by
  let L := (p:ℝ)*T^(p-2)
  have hl : 0 ≤ L := by unfold L; positivity
  have he (i j : Grid N) :
      |((y^(p-1)) i-(y^(p-1)) j)*(f i-f j)| ≤
      Q/2 * (((y^(p-1)) i-(y^(p-1)) j)*(y i-y j)) + L*(2*R)^2/(2*Q) := by
    apply (error_young hQ (power_coercive hp hp' (y i) (y j)) hl
      (power_slope hp hp' (hy i) (hy j))).trans
    refine add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hl) (by positivity))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      ((add_le_add (hf i) (hf j)).trans_eq (two_mul _).symm)) _
  have ha := (edges_abs _ _).trans (edges_mono K he)
  rw [bond_identity,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    edges_add,edges_scale,bond_identity,edges_left,av_const] at ha
  change _ ≤ _ + L*R^2/Q
  rw [diss]
  field_simp at ha ⊢
  linarith

end Kawasaki.Auxiliary
