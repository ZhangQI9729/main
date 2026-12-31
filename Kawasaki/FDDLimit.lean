import Kawasaki.JointLaws
import Kawasaki.WeakArray

/-! Passage of finite-dimensional invariance to a limit tested by
bounded continuous functions. The times need not be ordered. -/
open MeasureTheory Filter Finset
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Kawasaki

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure Ω'} [IsProbabilityMeasure P] {Y : ℝ → Ω' → E}

def FDDLimit (μ : ∀ n, Measure (Ω n)) (U : ∀ n, ℝ → Ω n → E)
    (P : Measure Ω') (Y : ℝ → Ω' → E) : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → ℝ), (∀ i, 0 ≤ t i) →
    ∀ F : (ι → E) →ᵇ ℝ, Tendsto (fun n => ∫ w, F (fun i => U n (t i) w) ∂μ n)
      atTop (𝓝 (∫ w, F (fun i => Y (t i) w) ∂P))

theorem joint_ext {ι : Type} [Fintype ι] {A B : Ω' → ι → E} (ha : Measurable A)
    (hb : Measurable B) (he : ∀ F : (ι → E) →ᵇ ℝ, (∫ w, F (A w) ∂P) = ∫ w, F (B w) ∂P) :
    P.map A = P.map B := by
  have hg : (⟨P.map A,inferInstance⟩ : FiniteMeasure (ι → E)) =
      ⟨P.map B,inferInstance⟩ := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro F
    change (∫ x, F x ∂P.map A) = ∫ x, F x ∂P.map B
    rw [integral_map ha.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map hb.aemeasurable F.continuous.aestronglyMeasurable]
    exact he F
  exact congrArg (fun M : FiniteMeasure (ι → E) => (M : Measure (ι → E))) hg

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure P] in
theorem FDDLimit.one {U : ∀ n, ℝ → Ω n → E} (hl : FDDLimit μ U P Y)
    {t : ℝ} (ht : 0 ≤ t) (F : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, F (U n t w) ∂μ n) atTop (𝓝 (∫ w, F (Y t w) ∂P)) :=
  hl Unit (fun _ => t) (fun _ => ht) (F.compContinuous ⟨fun u => u (),continuous_apply _⟩)

namespace FDDLimit
open JumpSystem
variable {S B : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (S n)]
    {J : ∀ n, JumpSystem (S n) (B n)} {ℓ : ∀ n, (J n).Schedule}
    {X : ∀ n, ℝ → Ω n → S n} {U : ∀ n, S n → E}
    (hl : FDDLimit μ (fun n t w => U n (X n t w)) P Y)
    (hy : ∀ t, 0 ≤ t → Measurable (Y t)) (hx : ∀ n, RawChain (ℓ n) (μ n) (X n))
include hl hy hx

theorem invariant (g : ℝ → ℝ) (hg : ∀ n, RawChain (ℓ n) (μ n) (fun t => X n (g t)))
    {ι : Type} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, 0 ≤ g (t i)) :
    P.map (fun w i => Y (t i) w) = P.map (fun w i => Y (g (t i)) w) := by
  apply joint_ext (measurable_pi_lambda _ fun i => hy _ (ht i))
    (measurable_pi_lambda _ fun i => hy _ (ht' i))
  intro F
  refine tendsto_nhds_unique (hl ι t ht F) ((hl ι (g ∘ t) ht' F).congr' ?_)
  exact Eventually.of_forall fun n => (hg n).observe (hx n) t (fun x => F (fun i => U n (x i)))

end FDDLimit
end Kawasaki
