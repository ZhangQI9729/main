import Kawasaki.Equilibrium

/-! L¹ maximal estimates for integrable fields and for the grid drift
approximation. The time bound uses stationarity alone. -/
open MeasureTheory Finset Real Filter
noncomputable section
namespace Kawasaki

theorem mean_sq_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hi : Integrable f μ) (hs : Integrable (fun w => f w ^ 2) μ) :
    (∫ w, f w ∂μ)^2 ≤ ∫ w, f w^2 ∂μ := by
  let c := ∫ w, f w ∂μ
  have he := integral_mono (hi.const_mul (2*c)) (hs.add (integrable_const (c^2)))
    (fun w => show 2*c*f w ≤ f w^2+c^2 by nlinarith [sq_nonneg (f w-c)])
  rw [integral_const_mul,integral_add' hs (integrable_const _),integral_const,
    probReal_univ,one_smul] at he
  unfold c at he; linarith

open JumpSystem
namespace JumpSystem.Chain
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {a T : ℝ}

theorem occupation_abs (h : Chain ℓ μ X) (f : S → ℝ) (ha : a ≤ T) (w : Ω) :
    peak (occupation X f a) a T w ≤ occupation X (fun x => |f x|) a T w := by
  apply peak_le ha
  intro r hr
  rw [← h.occupation_add _ _ r T w]
  apply le_add_of_le_of_nonneg _ (intervalIntegral.integral_nonneg hr.2 fun _ _ => abs_nonneg _)
  rw [occupation,occupation,intervalIntegral.integral_of_le hr.1,intervalIntegral.integral_of_le hr.1]
  exact abs_integral_le_integral_abs

theorem peak_int (h : Chain ℓ μ X) [IsProbabilityMeasure μ] (f : S → ℝ) (ha : a ≤ T) :
    Integrable (peak (occupation X f a) a T) μ :=
  (h.peak_occupation_lp f ha).integrable (by norm_num)

theorem peak_add (h : Chain ℓ μ X) (f g : S → ℝ) (ha : a ≤ T) (w : Ω) :
    peak (occupation X (f+g) a) a T w ≤ peak (occupation X f a) a T w +
      peak (occupation X g a) a T w := by
  apply peak_le ha
  intro r hr
  have he : occupation X (f+g) a r w = occupation X f a r w + occupation X g a r w :=
    intervalIntegral.integral_add (h.time_integrable _ _ _ _) (h.time_integrable _ _ _ _)
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((h.occupation_regular _ _ _).le_peak hr _)
    ((h.occupation_regular _ _ _).le_peak hr _))

variable [IsProbabilityMeasure μ] {hsym : J.Symmetric p}
    {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1} (h : Chain (stationary hsym hp h1) μ X)
include h

theorem peak_mean (f : S → ℝ) (ha : a ≤ T) :
    (∫ w, peak (occupation X f a) a T w ∂μ) ≤ (T-a)*∑ x, p x*|f x| := by
  simpa only [h.occupation_stationary _ ha] using
    integral_mono (h.peak_int _ ha) (h.occupation_integrable _ _ _) (h.occupation_abs f ha)

end JumpSystem.Chain

namespace Equilibrium
variable {a b T : ℝ} {ha : 0 < a} {N : ℕ} {K : Kac (Grid N)} {β : ℝ} {m : ℤ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)}
    (h : Equilibrium K β m ha b μ X)
include h

theorem peak_error (hT : 0 ≤ T) (f g : Config (Grid N) → ℝ) :
    (∫ w, peak (occupation X (f+g) 0) 0 T w ∂μ) ≤
      √(2*T^2+256*T) * K.resNorm β m (bonds (axes N)) (accel a b (mesh N)) f +
      T * ∑ σ, K.gibbs β m σ * |g σ| := by
  have hi := h.chain.peak_int f hT
  have hj := h.chain.peak_int g hT
  have he := integral_mono (h.chain.peak_int _ hT) (hi.add hj) (h.chain.peak_add f g hT)
  rw [integral_add' hi hj] at he
  apply he.trans
  refine add_le_add ?_ (by simpa only [sub_zero] using h.chain.peak_mean g hT)
  have hb := (mean_sq_bound hi (h.chain.peak_occupation_lp f hT).integrable_sq).trans
    (Kac.kipnis_varadhan h.chain hT f)
  rw [sub_zero] at hb
  have hc := Real.le_sqrt_of_sq_le hb
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq
    (K.resNorm_nonneg _ _ _ _ (accel_positive ha _ _) _)] at hc

end Equilibrium
end Kawasaki
