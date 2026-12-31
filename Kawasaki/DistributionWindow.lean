import Kawasaki.DistributionLaw

/-! Literal conditions of def:martingale on a single finite interval. The process can be arbitrary outside it. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}
    {W' : Type} [m' : MeasurableSpace W'] {R : Measure W'} [IsProbabilityMeasure R]
    {𝓖 : Filtration ℝ m'} {D' : ℝ → W' → ClassicalDual}
    {G' L' : W' × ℝ → Rough H} {B : RealMode → ℝ → W → ℝ} {B' : RealMode → ℝ → W' → ℝ}

def DualWickOn (P : Measure W) (D : ℝ → W → ClassicalDual)
    (c T : ℝ) (q : ℕ) (G : W × ℝ → Rough H) : Prop :=
  Measurable G ∧ (∀ᵐ w ∂P, MemLp (fun t => G (w,t)) 8 (timeLaw T)) ∧
    TendstoInMeasure P (fun J => asTimeLp (timeLaw T) 8
      (dualCut H D c q J)) atTop (asTimeLp (timeLaw T) 8 G)

structure DistributionWindow (P : Measure W) (𝓕 : Filtration ℝ m) (D : ℝ → W → ClassicalDual)
    (M a d ν A χ T : ℝ) (G L : W × ℝ → Rough H) : Prop where
  adapted : ∀ t ∈ Icc 0 T, Measurable[𝓕 t] (D t)
  regular : ∀ s : ℝ, 0 < s → ∀ᵐ w ∂P, ∃ f : C(Window T,Little H (-s)),
    ∀ t, classical (fromLittle H s (f t)) = D t w
  mass : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, (D t w).real ∧ (D t w).eval (basis 0) = M
  wick : 0 < χ → DualWickOn P D (wickScale a d ν) T 2 G ∧ DualWickOn P D (wickScale a d ν) T 3 L
  identities : DualIdentities P 𝓕 D L a d ν A χ T

omit [IsProbabilityMeasure P] in
theorem DistributionSolution.window (h : DistributionSolution P 𝓕 D M a d ν A χ G L) (ht : 0 ≤ T) :
    DistributionWindow P 𝓕 D M a d ν A χ T G L :=
  ⟨fun _ hu => h.adapted _ hu.1,fun s hs => h.regular s hs _ ht,
    h.mass.mono fun _ hw t hu => hw t hu.1,
    fun hc => ⟨⟨(h.wick hc).1.1,(h.wick hc).1.2 T ht⟩,(h.wick hc).2.1,
      (h.wick hc).2.2 T ht⟩,h.identities _ ht⟩

theorem regular_versions_on (ha : ∀ t ∈ Icc 0 T, Measurable[𝓕 t] (D t))
    (hr' : ∀ s : ℝ, 0 < s → ∀ᵐ w ∂P, ∃ f : C(Window T,Little H (-s)),
      ∀ t, classical (fromLittle H s (f t)) = D t w)
    (ht : 0 ≤ T) :
    ∃ Y : FieldVersions H W, ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D (clipTime T t) w := by
  have hr : AERegular H P (fun t => D (clipTime T t)) := by
    intro s hs U _
    filter_upwards [hr' s hs] with w hw
    obtain ⟨f,hf⟩ := hw
    let g : Window U → Window T := fun u => ⟨clipTime T u,clipTime_mem ht _⟩
    have hg : Continuous g := by unfold g clipTime; fun_prop
    exact ⟨⟨fun u => f (g u),f.continuous.comp hg⟩,fun u => hf (g u)⟩
  exact hr.versions fun t _ => (ha _ (clipTime_mem ht t)).mono (𝓕.le _) le_rfl

theorem DistributionWindow.versions (h : DistributionWindow P 𝓕 D M a d ν A χ T G L)
    (ht : 0 ≤ T) :
    ∃ Y : FieldVersions H W, ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D (clipTime T t) w :=
  regular_versions_on h.adapted h.regular ht

end Kawasaki

