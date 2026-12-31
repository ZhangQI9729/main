import Kawasaki.NormalSums

/-! Orthogonal sum of a prescribed noise with independent Gaussian
noise, on the product extension of the original probability space. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open ProbabilityTheory Submodule
namespace Isonormal
variable {D : Type} [MeasurableSpace D] {Q : Measure D} [IsProbabilityMeasure Q]

theorem mean (ξ : Isonormal P E) (x : E) : (∫ w, ξ.action x w ∂P) = 0 := by
  have he := integral_map (Lp.stronglyMeasurable (ξ.action x)).measurable.aemeasurable
    (measurable_id.aestronglyMeasurable (μ := P.map (ξ.action x)))
  rw [ξ.gaussian] at he
  exact he.symm.trans integral_id_gaussianReal

abbrev leftLift (P : Measure W) (Q : Measure D) [IsProbabilityMeasure Q] :
    Lp ℝ 2 P →ₗᵢ[ℝ] Lp ℝ 2 (P.prod Q) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst

abbrev rightLift (P : Measure W) (Q : Measure D) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Lp ℝ 2 Q →ₗᵢ[ℝ] Lp ℝ 2 (P.prod Q) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.snd measurePreserving_snd

omit [IsProbabilityMeasure P] in
theorem leftLift_eq (X : Lp ℝ 2 P) : ∀ᵐ z ∂P.prod Q, leftLift P Q X z = X z.1 :=
  Lp.coeFn_compMeasurePreserving X measurePreserving_fst

theorem rightLift_eq (Y : Lp ℝ 2 Q) : ∀ᵐ z ∂P.prod Q, rightLift P Q Y z = Y z.2 :=
  Lp.coeFn_compMeasurePreserving Y measurePreserving_snd

variable {X : Lp ℝ 2 P} {Y : Lp ℝ 2 Q}

theorem norm_add_sq (hm : (∫ w, Y w ∂Q) = 0) :
    ‖leftLift P Q X + rightLift P Q Y‖^2 = ‖X‖^2 + ‖Y‖^2 := by
  have he : inner ℝ (leftLift P Q X) (rightLift P Q Y) = 0 := by
    rw [random_inner]
    refine Eq.trans ?_ ((integral_prod_mul (μ := P) (ν := Q) (fun w => X w)
      (fun w => Y w)).trans (by rw [hm,mul_zero]))
    apply integral_congr_ae
    filter_upwards [leftLift_eq (Q := Q) X,rightLift_eq (P := P) Y] with z hx hy
    rw [hx,hy]
  simpa only [sq,LinearIsometry.norm_map] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he

theorem normal_add (hx : NormalWave X) (hy : NormalWave Y) (hm : (∫ w, Y w ∂Q) = 0) :
    NormalWave (leftLift P Q X + rightLift P Q Y) := by
  rw [NormalWave,transformOne,norm_add_sq hm]
  refine Eq.trans ?_ ((integral_prod_mul (μ := P) (ν := Q)
    (fun w => charWave (X w)) (fun w => charWave (Y w))).trans ?_)
  · apply integral_congr_ae
    filter_upwards [leftLift_eq (Q := Q) X,rightLift_eq (P := P) Y,
      Lp.coeFn_add (leftLift P Q X) (rightLift P Q Y)] with z hx' hy' he
    rw [he,Pi.add_apply,hx',hy',charWave_add]
  · unfold NormalWave transformOne at hx hy
    rw [hx,hy,← Complex.exp_add,Complex.ofReal_add]
    congr 1
    ring

end Isonormal
end Kawasaki
