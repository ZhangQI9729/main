import Kawasaki.EnergyCouple

/-! A diagonal sequence of couplings on a fixed event. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction

theorem vanishing_events [IsFiniteMeasure P] {S : ℕ → Set W}
    (hs : ∀ n, MeasurableSet (S n)) (ha : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∉ S n) :
    Tendsto (fun n => P (S n)) atTop (𝓝 0) := by
  have he := tendsto_lintegral_of_dominated_convergence
    (μ := P) (F := fun n => (S n).indicator 1) (f := 0) (fun _ => 1)
    (fun n => measurable_one.indicator (hs n))
    (fun n => ae_of_all _ fun w => indicator_le_self' (fun _ _ => zero_le_one) _)
    (by simp) (ha.mono fun w hw => tendsto_nhds_of_eventually_eq
      (hw.mono fun _ hn => indicator_of_notMem hn _))
  simpa only [lintegral_indicator_one (hs _),Pi.zero_apply,lintegral_zero] using he

theorem thin_events [IsFiniteMeasure P] {S : ℕ → ℕ → Set W}
    (hs : ∀ k n, MeasurableSet (S k n))
    (ha : ∀ k, ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∉ S k n) :
    ∃ φ : ℕ → ℕ, ∀ᵐ w ∂P, ∀ᶠ k in atTop, w ∉ S k (φ k) := by
  have he (k) : ∀ᶠ n in atTop, P (S k n) ≤ (2:ℝ≥0∞)⁻¹ ^ k :=
    (vanishing_events (hs k) (ha k)).eventually
      (ge_mem_nhds (pos_iff_ne_zero.mpr (pow_ne_zero k (by simp))))
  choose φ hφ using fun k => (he k).exists
  refine ⟨φ,ae_eventually_notMem ?_⟩
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hφ)
  simp [ENNReal.tsum_geometric,ENNReal.one_sub_inv_two]

namespace Evolution
variable (E : Evolution H M D ν A χ σ T) {R : ℝ}

theorem safe_meas (K : ℝ) : MeasurableSet (E.safe K) := E.G.good_meas _ _

theorem safe_limit : Tendsto (fun n : ℕ => E.Q.real (E.safe n)ᶜ) atTop (𝓝 0) := by
  have ht := vanishing_events (P := E.Q) (fun n : ℕ => (E.safe_meas n).compl) (by
    filter_upwards [E.works] with w hw
    exact (tendsto_natCast_atTop_atTop.eventually (E.G.eventual_good (hw 0))).mono
      fun _ hn hc => hc hn)
  simpa only [measureReal_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

end Evolution

end Kawasaki.Energy

