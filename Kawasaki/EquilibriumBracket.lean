import Kawasaki.FieldMP
import Kawasaki.Covariation

/-! The L² maximal estimate for the compensator implies hypothesis
(ii) of the field martingale criterion, uniformly on the time window. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem

theorem JumpSystem.Chain.compensator_event {S B W : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} [MeasurableSpace W] {P : Measure W}
    [IsProbabilityMeasure P] {X : ℝ → W → S} (h : Chain ℓ P X)
    (f g : S → ℝ) (c : ℝ) {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) :
    P.real (discrepancy T δ (J.compensator X f g 0) (fun t _ => t*c)) ≤
      (∫ w, peak (fun t u => J.compensator X f g 0 t u - t*c) 0 T w ^ 2 ∂P) / δ^2 := by
  let F (x) := J.bracket f g x - c
  have he (w) (t) (ht : t ∈ Icc 0 T) : J.compensator X f g 0 t w - t*c = occupation X F 0 t w := by
    unfold compensator occupation F
    rw [max_eq_right ht.1,intervalIntegral.integral_sub (h.time_integrable _ 0 t w)
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  let U := peak (occupation X F 0) 0 T
  have hu : peak (fun t u => J.compensator X f g 0 t u - t*c) 0 T = U :=
    funext fun w => peak_congr (he w)
  rw [hu,le_div_iff₀' (by positivity)]
  have hi : Integrable (fun w => U w ^ 2) P := (h.peak_occupation_lp F hT).integrable_sq
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (δ^2))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨t,ht,hw⟩
  rw [Real.dist_eq,he w t ht] at hw
  exact pow_le_pow_left₀ hδ.le (hw.le.trans ((h.occupation_regular F 0 T).le_peak ht w)) 2

variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {m : ℕ → ℤ} {F R : Plane → ℝ} {g r : ℝ}

theorem Equilibrium.lattice_bracket (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (h : RadialProfile F r) (hf : ContDiff ℝ ∞ F)
    (hR : AnnularProfile R) (hr : ContDiff ℝ ∞ R) (hn : Tendsto size atTop atTop)
    (hd : 0 < d) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hβ : ThermalTemperature size β g b)
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b))
    (hT : 0 ≤ T) : LatticeBracket μ X K β ha d b T := by
  intro p q δ hδ
  have he := (covariation hx h hf hR hr hn hd hg hb hb' hk hβ hX hT p.support q.support p.z q.z).div_const (δ^2)
  rw [zero_div] at he
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (hx n).chain.compensator_event _ _ _ hT hδ) he

end Kawasaki
