import Kawasaki.CommonLimit
import Kawasaki.StationaryLimit

/-! Transfer common path convergence to finite-dimensional laws and
the static canonical marginals used for Wick powers. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]

theorem WeakLimit.finite_times {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {T : ℝ} {Z : ∀ n, Ω n → DPath T E} {V : W → DPath T E}
    (h : WeakLimit μ Z P V) (hc : ∀ᵐ w ∂P, Continuous (V w).val) {ι : Type} [Fintype ι]
    (t : ι → Window T) :
    WeakLimit μ (fun n w i => Z n w (t i)) P (fun w i => V w (t i)) := by
  have hm : Measurable (fun (z : DPath T E) i => z (t i)) :=
    measurable_pi_lambda _ fun i => DPath.eval_measurable _
  exact h.mapping (fun z i => z (t i)) (fun n => hm.comp (h.meas n)) (hm.comp h.limit)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun _ => rfl)
    (hc.mono fun _ h' => continuousAt_pi.mpr fun _ => DPath.eval_continuousAt h' _)

namespace Equilibrium.CommonLimit
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {s b a d : ℝ} {ha : 0 < a}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {φ : ℕ → ℕ} {Y : FieldVersions H W} (hl : CommonLimit hx d φ P Y)
include hl

theorem fdd (hs : 0 < s) :
    FDDLimit (Ω := fun n => Ω (φ n)) (fun n => μ (φ n))
      (fun n t w => extendField H (-s) ((K (φ n)).gridX d b (X (φ n) t w))) P (Y.field hs) := by
  intro ι _ t ht F
  obtain ⟨T,hT⟩ := (finite_range t).bddAbove
  let v : ι → Window (max T 0) :=
    fun i => ⟨t i,ht i,(hT (mem_range_self i)).trans (le_max_left _ _)⟩
  exact ((hl s hs _ (le_max_right T 0)).finite_times
    (ae_of_all _ fun w => (windowPath (Y.field hs) (Y.continuous hs) id continuous_id
      (T := max T 0) (fun _ hu => hu.1) w).continuous) v).integral F

theorem law (hs : 0 < s) : ReversibleLaw P (Y.field hs) :=
  limit_law (size := fun n => size (φ n)) (K := fun n => K (φ n))
    (fun n => hx (φ n)) (hl.fdd hs) (fun t _ => Y.measurable hs t)

theorem grid (hs : 0 < s) : GridLimit H (fun n => size (φ n)) (fun n => K (φ n))
    (β ∘ φ) (m ∘ φ) d b (-s) (P.map (Y.field hs 0)) :=
  static_limit (fun n => hx (φ n)) (hl.fdd hs) (fun t _ => Y.measurable hs t) le_rfl

end Equilibrium.CommonLimit
end Kawasaki
