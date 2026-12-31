import Kawasaki.TiltedMP

/-! §8 p:limit-entropy, Step 3. The initial law is specified on
Fourier coefficients, using only finite groups of modes in e:init. -/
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

def gridSpectrum {N : ℕ} (K : Kac (Grid N)) (d b : ℝ) (σ : Config (Grid N)) :=
  fourierT (extension (fun x => ((K.gridX d b σ x):ℂ)))

def InitialFourier (π : ∀ n, ProbabilityMeasure (Config (Grid (size n))))
    (K : ∀ n, Kac (Grid (size n))) (d b : ℝ) (π₀ : ProbabilityMeasure Spectrum) :=
  ∀ S : Finset Frequency,
    WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (π n).toMeasure)
      (fun n σ => S.restrict (gridSpectrum (K n) d b σ)) (π₀ : Measure Spectrum) S.restrict

def FieldVersions.initial (Y : FieldVersions H W) := coeff H (-1) ∘ Y.field zero_lt_one 0

theorem FieldVersions.initial_meas (Y : FieldVersions H W) : Measurable Y.initial :=
  (coeff_embedding H _).measurable.comp (Y.measurable _ _)

theorem FieldVersions.initial_support (Y : FieldVersions H W) (w : W) :
    Y.initial w ∈ allNegative H := by
  apply mem_iInter.mpr
  intro i
  have h : 0 < 1/((i:ℝ)+1) := by positivity
  exact ⟨Y.field h 0 w,Y.consistent h zero_lt_one w le_rfl⟩

theorem WeakLimit.unique {E V : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace V] {R : Measure V} [IsProbabilityMeasure R]
    {Z : ∀ n, Ω n → E} {U : W → E} {U' : V → E}
    (hl : WeakLimit μ Z P U) (hl' : WeakLimit μ Z R U') :
    P.map U = R.map U' :=
  congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hl.tendsto hl'.tendsto)

theorem WeakLimit.source {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → Type} [∀ n, MeasurableSpace (S n)] {π : ∀ n, Measure (S n)}
    [∀ n, IsProbabilityMeasure (π n)] {Z : ∀ n, S n → E} {U : W → E}
    (hl : WeakLimit π Z P U) (A : ∀ n, Ω n → S n)
    (hm : ∀ n, Measurable (A n)) (he : ∀ n, (μ n).map (A n) = π n) :
    WeakLimit μ (fun n w => Z n (A n w)) P U := by
  refine ⟨fun n => (hl.meas n).comp (hm n),hl.limit,hl.tendsto.congr fun n => ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change (π n).map (Z n) = (μ n).map (Z n ∘ A n)
  rw [← Measure.map_map (hl.meas n) (hm n),he]

variable {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {π₀ : ProbabilityMeasure Spectrum}

set_option maxHeartbeats 430000 in
omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Equilibrium.ObservedLimit.initial (hl : ObservedLimit hx η d φ P Y)
    (hφ : Tendsto φ atTop atTop) (hinit : InitialFourier π K d b π₀)
    (hπ : ∀ n, (η n).map (X n 0) = (π n).toMeasure) :
    P.map Y.initial = π₀ := by
  apply coordinate_law (c := id) (fun k => measurable_pi_apply k) Function.injective_id
  intro S
  change (P.map Y.initial).map S.restrict = (π₀ : Measure Spectrum).map S.restrict
  rw [Measure.map_map (Finset.measurable_restrict S) Y.initial_meas]
  let t : Window 0 := ⟨0,le_rfl,le_rfl⟩
  let f := fun y : DPath 0 (Little H (-1)) => S.restrict (coeff H (-1) (y t))
  have hc : Continuous (fun v : Little H (-1) => S.restrict (coeff H _ v)) :=
    continuous_pi fun i => coeff_cont _ _ i
  have hm : Measurable f := hc.measurable.comp (DPath.eval_measurable t)
  have hp := hl 1 zero_lt_one 0 le_rfl
  have hr := ((hinit S).source (μ := η) (fun n => X n 0)
    (fun n => (hx n).chain.measurable 0) hπ).subseq hφ
  apply WeakLimit.unique _ hr
  refine hp.mapping f hr.meas ((Finset.measurable_restrict S).comp Y.initial_meas)
    ?_ (ae_of_all _ fun _ => rfl) ?_
  · refine Eventually.of_forall fun n => ae_of_all _ fun w => ?_
    unfold f
    exact congrArg (fun y : Spectrum => S.restrict y) (extendField_fourier H (-1)
      ((K (φ n)).gridX d b (X (φ n) 0 w))).symm
  exact ae_of_all _ fun w => hc.continuousAt.comp (DPath.eval_continuousAt
    (windowPath _ (Y.continuous zero_lt_one) id continuous_id (T := 0) (fun _ hs => hs.1) w).continuous t)

end Kawasaki
