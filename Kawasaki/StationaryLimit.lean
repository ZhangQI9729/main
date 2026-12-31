import Kawasaki.PathInvariance
import Kawasaki.StaticLimit

/-! Stationarity and reversibility for the extended grid process
pass to any limit in finite-dimensional distributions. -/
open MeasureTheory Filter Finset
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Kawasaki.Equilibrium
open JumpSystem
variable {ρ : Plane → ℝ} {h : Cutoff ρ} {s d b a : ℝ} {ha : 0 < a}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {β : ℕ → ℝ} {m : ℕ → ℤ} {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {Y : ℝ → Ω' → Little h s}
    (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (hl : FDDLimit μ (fun n t w => extendField h s ((K n).gridX d b (X n t w))) P Y)
    (hy : ∀ t, 0 ≤ t → Measurable (Y t))
include hx hl hy

theorem limit_law : ReversibleLaw P Y := by
  have hi := FDDLimit.invariant (U := fun n σ => extendField h s ((K n).gridX d b σ))
    hl hy (fun n => (hx n).chain.toRawChain)
  refine ⟨hy,?_,?_⟩
  · intro c _ ι _ t ht ht'
    exact hi _ (fun n => (hx n).chain.toRawChain.shift_raw c) t ht ht'
  · intro T _ ι _ t ht ht'
    exact hi _ (fun n => (hx n).chain.toRawChain.reverse_raw T) t ht ht'

omit [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure P] in
theorem static_limit {t : ℝ} (ht : 0 ≤ t) : GridLimit h size K β m d b s (P.map (Y t)) := by
  intro F
  rw [integral_map (hy _ ht).aemeasurable F.continuous.aestronglyMeasurable]
  apply (hl.one ht F).congr'
  exact Eventually.of_forall fun n => (hx n).chain.marginal t
    (fun σ => F (extendField h s ((K n).gridX d b σ)))

end Kawasaki.Equilibrium

