import Kawasaki.FutureTransforms

/-! The eventwise Fourier identity survives adding an independent
random variable and taking a limit in L². -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace WaveFactor
variable {D : Type} [MeasurableSpace D] {Q : Measure D} [IsProbabilityMeasure Q]
    {A : Set W} {F : W → ℝ}

theorem independent_add (hf : WaveFactor P A F) (ha : MeasurableSet A) (G : D → ℝ) :
    WaveFactor (P.prod Q) (Prod.fst ⁻¹' A) (fun z => F z.1 + G z.2) := by
  unfold WaveFactor at *
  simp_rw [charWave_add]
  rw [measurePreserving_fst.measureReal_preimage ha.nullMeasurableSet,
    ← Set.prod_univ,← Measure.prod_restrict,Measure.restrict_univ,
    integral_prod_mul (fun w => charWave (F w)) (fun z => charWave (G z)),
    integral_prod_mul (fun w => charWave (F w)) (fun z => charWave (G z)),hf,smul_mul_assoc]

theorem restricted_lip (A : Set W) :
    LipschitzWith 1 (fun X : Lp ℝ 2 P => ∫ w in A, charWave (X w) ∂P) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul,
    ← integral_sub (wave_int X).integrableOn (wave_int Y).integrableOn]
  have hi := ((Lp.memLp (X-Y)).integrable (by norm_num)).abs
  refine le_trans ?_ ((setIntegral_le_integral (s := A) hi
    (ae_of_all _ fun _ => abs_nonneg _)).trans (random_first (X-Y)))
  apply norm_integral_le_of_norm_le hi.integrableOn
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub X Y)] with w hw
  rw [hw,Pi.sub_apply]
  exact wave_lipschitz _ _

theorem closed (P : Measure W) [IsProbabilityMeasure P] (A : Set W) :
    IsClosed {X : Lp ℝ 2 P | WaveFactor P A X} :=
  isClosed_eq (restricted_lip A).continuous (continuous_const.smul transformOne_lip.continuous)

end WaveFactor
end Kawasaki
