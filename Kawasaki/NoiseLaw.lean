import Kawasaki.BrownianMotion
import Mathlib.Probability.Independence.InfinitePi

/-! Equality of process laws on different probability spaces from
the temporal recursion for covariance-diagonal martingales. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
variable {W' : Type} [m' : MeasurableSpace W'] {R : Measure W'} [IsProbabilityMeasure R]
    {𝓖 : Filtration ℝ m'} {C : ι → ℝ → W' → ℝ}

theorem pi_law_ext {J E : Type} [MeasurableSpace E] {μ η : Measure (J → E)} [IsFiniteMeasure μ]
    (h : ∀ S : Finset J, μ.map S.restrict = η.map S.restrict) : μ = η :=
  IsProjectiveLimit.unique (P := fun S => μ.map S.restrict) (fun _ => rfl) (fun S => (h S).symm)

namespace GlobalDiagonal
open BrownianTimes
variable (h : GlobalDiagonal P 𝓕 B v) (g : GlobalDiagonal R 𝓖 C v)
include h g

theorem finite_scalar (i : ι) (S : Finset ℝ≥0) :
    P.map (fun w (t : S) => B i t.val.val w) =
    R.map (fun w (t : S) => C i t.val.val w) := by
  obtain ⟨T,hT⟩ := S.exists_le
  let t (r : S) : Window T := ⟨r.val,r.val.property,hT _ r.property⟩
  let D := Finset.univ.image t
  let e (r : S) : D := ⟨t r,Finset.mem_image_of_mem t (Finset.mem_univ r)⟩
  let f : Unit → ι := fun _ => i
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨μ,_,hμ⟩ := finiteLaw (v ∘ f) D
  have h1 := hμ ((h T T.property).reindex hf)
  have h2 := hμ ((g T T.property).reindex hf)
  let F (x : Unit → ↥D → ℝ) (r : S) := x () (e r)
  have hm : Measurable F := measurable_pi_lambda _ fun r =>
    (measurable_pi_apply (e r)).comp (measurable_pi_apply ())
  exact (h1.map hm).law.trans (h2.map hm).law.symm

theorem scalar_law (i : ι) :
    P.map (fun w (t : ℝ≥0) => B i t.val w) =
    R.map (fun w (t : ℝ≥0) => C i t.val w) := by
  apply pi_law_ext
  intro S
  rw [Measure.map_map (Finset.measurable_restrict _) (measurable_pi_lambda _ (h.measurable i)),
    Measure.map_map (Finset.measurable_restrict _) (measurable_pi_lambda _ (g.measurable i))]
  exact h.finite_scalar g i S

theorem same_law :
    P.map (fun w i (t : ℝ≥0) => B i t.val w) =
    R.map (fun w i (t : ℝ≥0) => C i t.val w) := by
  have h₁ := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun i w (t : ℝ≥0) => B i t.val w) fun i => measurable_pi_lambda _ (h.measurable i)).mp
    h.independent
  have h₂ := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun i w (t : ℝ≥0) => C i t.val w) fun i => measurable_pi_lambda _ (g.measurable i)).mp
    g.independent
  rw [h₁,h₂]
  simp_rw [h.scalar_law g]

end GlobalDiagonal
end Kawasaki
