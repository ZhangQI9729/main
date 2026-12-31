import Kawasaki.PathConvergence

/-! §7 th:identify, passage from the identification of stationary
marginals to full static convergence. This step needs no uniqueness
in law for the SPDE. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ η : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {D ν A χ : ℝ} {φ : ℕ → ℕ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : FieldVersions H W}

theorem WeakLimit.push {S : ℕ → Type} [∀ n, MeasurableSpace (S n)] {π : ∀ n, Measure (S n)}
    [∀ n, IsProbabilityMeasure (π n)]
    {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {F : ∀ n, S n → E} {U : W → E} {Z : ∀ n, Ω n → S n}
    (hl : WeakLimit μ (fun n w => F n (Z n w)) P U)
    (hm : ∀ n, Measurable (F n)) (hz : ∀ n, Measurable (Z n)) (he : ∀ n, (μ n).map (Z n) = π n) :
    WeakLimit π F P U := by
  refine ⟨hm,hl.limit,hl.tendsto.congr fun n => ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change (μ n).map (F n ∘ Z n) = (π n).map (F n)
  rw [← Measure.map_map (hm n) (hz n),he]

namespace Equilibrium
variable {M : ℝ} {Φ : ProbabilityMeasure Spectrum}

theorem CommonLimit.static (hl : CommonLimit hx d φ P Y) (hs : 0 < s) :
    WeakLimit (Ω := fun n => Config (Grid (size (φ n))))
      (fun n => (hx (φ n)).initialLaw.toMeasure)
      (fun n => observedField H (-s) K d b (φ n)) P (Y.field hs 0) := by
  let t : Window 0 := ⟨0,le_rfl,le_rfl⟩
  have hp := hl s hs 0 le_rfl
  refine WeakLimit.push (μ := fun n => μ (φ n)) (Ω := fun n => Ω (φ n)) (Z := fun n => X (φ n) 0)
    ?_ (fun _ => measurable_of_countable _) (fun n => (hx (φ n)).chain.measurable 0)
    (fun n => (hx (φ n)).marginal 0)
  exact hp.mapping (fun y => y t) (fun n => (DPath.eval_measurable t).comp (hp.meas n))
    (Y.measurable _ _) (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun _ => rfl) (ae_of_all _ fun w => DPath.eval_continuousAt
      (windowPath _ (Y.continuous hs) id continuous_id (T := 0) (fun _ hu => hu.1) w).continuous t)

variable (h : FieldEstimates hx H d M ν A χ) (hg : StationaryMarginal H M a d ν A χ Φ)
include h hg

theorem static_convergence {R : Measure W} [IsProbabilityMeasure R] {Z : W → Little H (-s)}
    (hs : 0 < s) (hz : Measurable Z) (hΦ : R.map (coeff H (-s) ∘ Z) = Φ) :
    WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (hx n).initialLaw.toMeasure)
      (observedField H (-s) K d b) R Z := by
  refine WeakLimit.of_further (fun _ => measurable_of_countable _) hz fun ψ hψ => ?_
  have hb : BoundedEntropy μ μ := ⟨0,by simp,fun n => by simp⟩
  obtain ⟨u,_,_,_,Q,_,_,Y,_,hl⟩ := further_limit hx hb h.tight hψ
  obtain ⟨_,_,hq⟩ := h.stationary hl.reference hl.sub.tendsto_atTop
  refine ⟨u,(hl.reference.static hs).law hz ?_⟩
  apply (coeff_embedding H _).map_injective
  rw [Measure.map_map (coeff_embedding H _).measurable (Y.measurable hs _),
    Measure.map_map (coeff_embedding H _).measurable hz,hΦ,
    show coeff H (-s) ∘ Y.field hs 0 = Y.initial from
      funext fun w => Y.consistent hs zero_lt_one w le_rfl]
  exact hg hq

theorem spectrum_convergence :
    Tendsto (fun n => (hx n).initialLaw.map
      (measurable_of_countable (gridSpectrum (K n) d b)).aemeasurable) atTop (𝓝 Φ) := by
  obtain ⟨φ,W,mW,Q,hQ,Y,hφ,hl⟩ := common_limit hx h.tight
  obtain ⟨_,_,hq⟩ := h.stationary hl hφ.tendsto_atTop
  have hu := hg hq
  have hs := static_convergence h hg zero_lt_one (Y.measurable zero_lt_one 0) hu
  letI := TopologicalSpace.metrizableSpaceMetric Spectrum
  have he := (hs.continuous (continuous_pi (coeff_cont H (-1)))).tendsto
  rw [show Φ = probLaw Q Y.initial_meas from ProbabilityMeasure.toMeasure_injective hu.symm]
  refine he.congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact congrArg (Measure.map · (hx n).initialLaw.toMeasure)
    (funext fun σ => extendField_fourier H (-1) _)

end Equilibrium
end Kawasaki
