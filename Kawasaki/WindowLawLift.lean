import Kawasaki.DualHistory

/-! Transfer an arbitrary weak limit in one path space to the consistent versions reconstructed from it. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {ℓ : ∀ n, ((K n).gridHeat (β n) ha b).Schedule}
    {hx : ∀ n, Chain (ℓ n) (μ n) (X n)}
variable {ν A χ M : ℝ} {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W} {G L : W × ℝ → Rough H} {D : ℝ → W → ClassicalDual}
    {Z : W → DPath T (Little H (-s))} {hs : 0 < s}


theorem weak_window_lift
    (ht : 0 ≤ T) (hs : 0 < s) (hs' : s ≤ 1)
    (hl : WeakLimit μ (fun n => (hx n).window T (observedField H (-s) K d b n)) P Z)
    (hz : ∀ᵐ w ∂P, ∀ t : Window T, classical (fromLittle H s (Z w t)) = D t w)
    (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w) :
    WeakLimit μ (fun n => (hx n).window T (observedField H (-1) K d b n)) P
      (Y.path zero_lt_one T) := by
  apply weak_window_one ht hs' hs
  refine hl.mapping id hl.meas (Y.path_meas _ ht)
    (Eventually.of_forall fun n => ae_of_all _ fun w => rfl) ?_
    (ae_of_all _ fun _ => continuousAt_id)
  filter_upwards [hz,he] with w hw hy
  apply DPath.ext
  intro t
  have hx : classical (fromLittle H s (Y.field hs t w)) = classical (fromLittle H s (Z w t)) := by
    rw [Y.from_asDual hs t.property.1,hy t t.property,hw t]
  have hu := congrArg modes (classical.injective hx)
  rw [modes_little H hs.le,modes_little H hs.le] at hu
  exact coeff_injective H _ hu

end Kawasaki

