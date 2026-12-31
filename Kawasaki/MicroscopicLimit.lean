import Kawasaki.FutureWindow
import Kawasaki.DistributionMain

/-! Path convergence for any realization started in the specified microscopic law. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ η : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {Φ π₀ : ProbabilityMeasure Spectrum}
    {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {πD : ProbabilityMeasure TorusDist}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W}

def MicroscopicLimit (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ)
    (ha : 0 < a) (b d : ℝ) (π : ∀ n, ProbabilityMeasure (Config (Grid (size n))))
    (P : Measure W) [IsProbabilityMeasure P] (Y : FieldVersions H W) :=
  ∀ {Λ : ℕ → Type} [∀ n, MeasurableSpace (Λ n)] {γ : ∀ n, Measure (Λ n)}
    [∀ n, IsProbabilityMeasure (γ n)] {Z : ∀ n, ℝ → Λ n → Config (Grid (size n))}
    {ℓ : ∀ n, (heatArray K β ha b n).Schedule} (hz : ∀ n, Chain (ℓ n) (γ n) (Z n)),
    (∀ n, (ℓ n).Runs 0) → (∀ n, (γ n).map (Z n 0) = (π n).toMeasure) →
    ∀ s : ℝ, ∀ hs : 0 < s, ∀ T, 0 ≤ T →
      WeakLimit γ (fun n => (hz n).window T (observedField H (-s) K d b n)) P (Y.path hs T) ∧
      WeakLimit γ (fun n w => sobolevPath H hs ((hz n).window T
        (observedField H (-(s/2)) K d b n) w)) P (sobolevPath H hs ∘ Y.path (half_pos hs) T)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Equilibrium.ObservedLimit.arbitrary (hl : ObservedLimit hx η d id P Y)
    (hπ : ∀ n, InitialChange (μ n) (η n) (X n 0) (π n)) :
    MicroscopicLimit K β ha b d π P Y := by
  intro Λ mΛ γ hγ Z ℓ hz hr hi
  have hlaw (s : ℝ) (T : ℝ) (ht : 0 ≤ T) (n : ℕ) :
      (η n).map ((hx n).fieldPath H d s T) =
        (γ n).map ((hz n).window T (observedField H (-s) K d b n)) := by
    obtain ⟨l,hr',g⟩ := (hx n).chain.change_initial (fun _ _ => rfl) (hπ n)
    have he : (η n).map (forwardPath (X n) 0) = (γ n).map (Z n 0) := by
      rw [forward_eq _ le_rfl,(hπ n).init,hi]
    have he' := g.future_law (hz n) hr' (hr n) he ht (observedField H (-s) K d b n)
    have heq : (hx n).fieldPath H d s T = g.window T (observedField H (-s) K d b n) := by
      funext w
      apply DPath.ext
      intro t
      rw [Chain.window_eval,forward_eq _ t.property.1]
      rfl
    rw [heq]
    exact he'
  have hlimit (s : ℝ) (hs : 0 < s) (T : ℝ) (ht : 0 ≤ T) :
      WeakLimit γ (fun n => (hz n).window T (observedField H (-s) K d b n)) P (Y.path hs T) := by
    refine ⟨fun n => (hz n).measurable_window ht _,Y.path_meas hs ht,?_⟩
    apply Tendsto.congr' _ (hl s hs T ht).tendsto
    exact Eventually.of_forall fun n => ProbabilityMeasure.toMeasure_injective (hlaw s T ht n)
  exact fun s hs T ht => ⟨hlimit s hs T ht,sobolev_limit H hs (hlimit _ (half_pos hs) T ht)⟩

end Kawasaki

