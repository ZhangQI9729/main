import Kawasaki.LogDerivative

/-! The finite shift formula holds for all bounded Borel tests on
the whole sequence space by cofinality of the finite projections. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}

variable {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ] {S : Finset J}

def move (i : J) (a : ℝ) (z : (J → ℝ) × ℝ) := shift i (z.2*a) z.1

theorem move_meas (i : J) (a : ℝ) : Measurable (move i a) :=
  (shift_joint i).comp (show Measurable (fun z : (J → ℝ) × ℝ => (z.1,z.2*a)) from
    measurable_fst.prodMk (measurable_snd.mul_const a))

omit [DecidableEq J] in
theorem map_positive {Δ : Type} [MeasurableSpace Δ] (R : Measure Δ) {Z : Δ → J → ℝ}
    (hZ : Measurable Z) (W : Δ → ℝ) (S : Finset J) :
    (positiveLaw R Z W).map S.restrict = positiveLaw R (S.restrict ∘ Z) W :=
  Measure.map_map S.measurable_restrict hZ

namespace LogDerivative
variable (h : LogDerivative μ i G)
include h

theorem translate_law (a : ℝ) :
    μ.map (shift i a) + positiveLaw (μ.prod unitTime) (move i a) (-(fun z => a * G z.1)) =
      μ.map id + positiveLaw (μ.prod unitTime) (move i a) (fun z => a * G z.1) := by
  have hi : Integrable (fun z => a * G z.1) (μ.prod unitTime) :=
    (h.int.const_mul a).comp_fst unitTime
  haveI := finiteLaw (move i a) hi.neg
  haveI := finiteLaw (move i a) hi
  apply pi_law_ext
  intro T
  let S := insert i T
  have hs : i ∈ S := Finset.mem_insert_self _ _
  have hm : Measurable (S.restrict : (J → ℝ) → (S → ℝ)) := S.measurable_restrict
  apply subprojection (S := S) _ (Finset.subset_insert _ _)
  rw [Measure.map_add _ _ hm,Measure.map_add _ _ hm,
    map_positive _ (move_meas i a),map_positive _ (move_meas i a),
    Measure.map_map hm (shift_meas i a),Measure.map_id]
  exact signed_law hm (hm.comp (shift_meas _ _)) (hm.comp (move_meas _ _))
    (measurable_const.mul (h.meas.comp measurable_fst)) hi (fun θ => h.integrated_char hs θ a)

theorem translate_test (a : ℝ) (hf : Measurable F) (hb : ∀ x, ‖F x‖ ≤ b) :
    (∫ x, F (shift i a x) ∂μ) - (∫ x, F x ∂μ) =
      ∫ z, a * G z.1 * F (shift i (z.2*a) z.1) ∂μ.prod unitTime := by
  have hi : Integrable (fun z => a * G z.1) (μ.prod unitTime) :=
    (h.int.const_mul a).comp_fst unitTime
  apply (law_iff measurable_id (shift_meas i a) (move_meas i a)
    (measurable_const.mul (h.meas.comp measurable_fst)) hi hf hb).mp
  simp only [Function.comp_apply]
  rw [h.translate_law]

end LogDerivative
end Kawasaki.Reversal
