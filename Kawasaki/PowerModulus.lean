import Kawasaki.CriticalTranslations

/-! Scaling of the lower moments and the first difference of a
polynomial on a probability grid. Both estimates include p = 2. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
variable {u v b L : ℝ}

theorem unit_lower {x : ℝ} (hx : 0 ≤ x) (hp : q ≤ p) : x^q ≤ 1+x^p := by
  rcases le_total x 1 with he|he
  · exact (pow_le_one₀ hx he).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ he hp).trans (le_add_of_nonneg_left zero_le_one)

theorem moment_rescale (hu : 0 < u) (h : momentGrid y p ≤ u^p) (hq : q ≤ p) :
    momentGrid y q ≤ 2*u^q := by
  let z := fun i => y i / u
  have he (k) : momentGrid z k = (u^k)⁻¹ * momentGrid y k := by
    simp only [z,momentGrid,abs_div,abs_of_pos hu,div_pow]
    simp only [div_eq_inv_mul,av_mul]
  have ht := moment_lower z hq
  rw [he,he,inv_mul_le_iff₀ (by positivity)] at ht
  have hx : (u^p)⁻¹ * momentGrid y p ≤ 1 := (inv_mul_le_iff₀ (by positivity)).mpr (by rwa [mul_one])
  exact ht.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hx)
    (pow_nonneg hu.le _)).trans_eq (by ring))

theorem normalized_product (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 2 ≤ p) (hq : q ≤ p) :
    u^q*v ≤ 1+u^(p+2)+v^p := by
  rcases le_total v (u^2) with h|h
  · apply (mul_le_mul_of_nonneg_left h (pow_nonneg hu q)).trans
    rw [← pow_add]
    exact (unit_lower hu (Nat.add_le_add_right hq 2)).trans (le_add_of_nonneg_right (by positivity))
  rcases le_total u 1 with h'|h'
  · apply (mul_le_of_le_one_left hv (pow_le_one₀ hu h')).trans
    have hl := unit_lower hv (by omega : 1 ≤ p)
    rw [pow_one] at hl
    linarith [pow_nonneg hu (p+2)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h' (by omega : q ≤ 2*(p-1))) hv).trans
  rw [pow_mul]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h (p-1)) hv).trans
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  exact le_add_of_nonneg_left (by positivity)

theorem power_point {x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hp : 2 ≤ p) (hq : q ≤ p+1) :
    |x^q-y^q| ≤ (q*u^(q-1)*v) *
      (1+(u^(p+2))⁻¹ * |x|^(p+2)+(u^(p+2))⁻¹ * |y|^(p+2)+(v^p)⁻¹ * |x-y|^p) := by
  let M := max |x| |y|
  have hm : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have ht := normalized_product (div_nonneg hm hu.le)
    (div_nonneg (abs_nonneg (x-y)) hv.le) hp (by omega : q-1 ≤ p)
  have hh : M^(p+2) ≤ |x|^(p+2)+|y|^(p+2) := by
    unfold M
    rcases max_choice |x| |y| with he|he <;> rw [he] <;> simp
  apply (abs_pow_sub_pow_le _ _ _).trans
  have he : |x-y| * q * M^(q-1) = (q*u^(q-1)*v)*((M/u)^(q-1)*(|x-y|/v)) := by
    rw [div_pow]; field_simp
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ht.trans
  simp only [div_pow]
  simp only [div_eq_inv_mul]
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (u^(p+2))⁻¹)]

theorem power_l1 (hu : 0 < u) (hv : 0 < v)
    (hp : 2 ≤ p) (hq : q ≤ p+1) (z : Grid N)
    (hy : momentGrid y (p+2) ≤ u^(p+2))
    (ht : momentGrid (deltaGrid z y) p ≤ v^p*L) :
    momentGrid (deltaGrid z (y^q)) 1 ≤ (q*u^(q-1)*v)*(3+L) := by
  have h1 : (u^(p+2))⁻¹ * momentGrid y (p+2) ≤ 1 :=
    (inv_mul_le_iff₀ (by positivity)).mpr (by rwa [mul_one])
  have h2 : (v^p)⁻¹ * momentGrid (deltaGrid z y) p ≤ L :=
    (inv_mul_le_iff₀ (by positivity)).mpr ht
  simp only [momentGrid,deltaGrid,Pi.pow_apply,pow_one]
  apply (av_mono fun i => power_point (x := y (i+z)) (y := y i) hu hv hp hq).trans
  simp only [av_mul,av_add,av_const]
  rw [av_shift (fun x => |y x|^(p+2))]
  simp only [momentGrid,deltaGrid] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Kawasaki.Auxiliary
