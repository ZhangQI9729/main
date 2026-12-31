import Kawasaki.IntegratedPath
import Kawasaki.PeakDynkin

/-! Common setting for the finite-state martingale criterion. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T t : ℝ} {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {S B : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Fintype (B n)]
    {J : ∀ n, JumpSystem (S n) (B n)} {ℓ : ∀ n, (J n).Schedule}
    {X : ∀ n, ℝ → Ω n → S n} {hx : ∀ n, Chain (ℓ n) (μ n) (X n)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : ∀ n, S n → E}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : ℝ → W → E} {hm : ∀ t, Measurable (Y t)}
    {hc : ∀ w, ContinuousOn (fun r => Y r w) (Ici 0)}

structure ChainLimit (hx : ∀ n, Chain (ℓ n) (μ n) (X n)) (F : ∀ n, S n → E)
    (P : Measure W) [IsProbabilityMeasure P] (hm : ∀ t, Measurable (Y t))
    (hc : ∀ w, ContinuousOn (fun r => Y r w) (Ici 0)) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  runs : ∀ n, (ℓ n).Runs 0
  frozen : ∀ r, r ≤ 0 → Y r = Y 0
  weak : WeakLimit μ (fun n => (hx n).window T (F n)) P (continuousWindow Y hc T)

namespace ChainLimit
variable (hl : ChainLimit hx F P hm hc T)
include hl

theorem observes :
    PathObservation (fun n => (hx n).past) (fun n => (hx n).window T (F n))
      (naturalPast hm) (continuousWindow Y hc T) := by
  refine ⟨fun w => (windowPath Y hc id continuous_id (T := T) (fun _ h => h.1) w).continuous,
    fun s hs _ n => (hx n).past_window hs (F n),
    fun s hs _ => measurable_continuousWindow hs (fun _ _ => hm _) hc,?_⟩
  intro s hs hs'
  exact naturalPast_le hm hs (fun _ _ => rfl) hl.frozen

omit [NormedSpace ℝ E] in
theorem cutoff_version {b : ℕ → E → ℝ} {A : ℝ → W → ℝ}
    (hb : ∀ j, Continuous (b j))
    (hu : UniformProb P T (fun j => integrated Y (b j)) A) :
    ∃ D, AdaptedVersion P (naturalPast hm) T A D :=
  hu.version _ (fun _ => integrated_start _ _)
    (fun j _ ht => integrated_adapted hm hc (hb j).measurable ht.1)
    (fun j w => integrated_cont hc (hb j) hl.nonneg w)

end ChainLimit
end Kawasaki
