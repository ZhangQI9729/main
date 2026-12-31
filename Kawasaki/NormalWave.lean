import Kawasaki.LevyGaussian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Characteristic functions on real L². The Gaussian identity at
frequency one passes to the norm closure. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem wave_lipschitz (x y : ℝ) : ‖charWave x - charWave y‖ ≤ |x-y| := by
  have he : charWave x - charWave y = (charWave (x-y) - 1) * charWave y := by
    rw [sub_mul,one_mul,← charWave_add,sub_add_cancel]
  rw [he,norm_mul,norm_charWave,mul_one,charWave,mul_comm _ Complex.I,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

omit [IsProbabilityMeasure P] in
theorem random_inner (X Y : Lp ℝ 2 P) : inner ℝ X Y = ∫ w, X w * Y w ∂P := by
  rw [L2.inner_def]
  simp [RCLike.inner_apply,mul_comm]

omit [IsProbabilityMeasure P] in
theorem random_second (X : Lp ℝ 2 P) : (∫ w, X w ^ 2 ∂P) = ‖X‖^2 := by
  simp only [sq,← random_inner,real_inner_self_eq_norm_mul_norm]

def transformOne (X : Lp ℝ 2 P) := ∫ w, charWave (X w) ∂P
def NormalWave (X : Lp ℝ 2 P) : Prop := transformOne X = Complex.exp (-((‖X‖^2:ℝ):ℂ) / 2)

theorem wave_int (X : Lp ℝ 2 P) : Integrable (fun w => charWave (X w)) P :=
  Integrable.of_bound (charWave_cont.measurable.comp (Lp.stronglyMeasurable X).measurable).aestronglyMeasurable
    1 (ae_of_all _ fun _ => (norm_charWave _).le)

theorem random_first (X : Lp ℝ 2 P) : ∫ w, |X w| ∂P ≤ ‖X‖ := by
  have hi := real_cauchy (memLp_const (1:ℝ) (μ := P) (p := 2)) (Lp.memLp X)
  simpa [random_second,Real.sqrt_sq (norm_nonneg X)] using hi

theorem transformOne_lip : LipschitzWith 1 (transformOne (P := P)) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul,transformOne,transformOne,
    ← integral_sub (wave_int X) (wave_int Y)]
  refine le_trans ?_ (random_first (X-Y))
  apply norm_integral_le_of_norm_le ((Lp.memLp (X-Y)).integrable (by norm_num)).abs
  filter_upwards [Lp.coeFn_sub X Y] with w hw
  rw [hw,Pi.sub_apply]
  exact wave_lipschitz _ _

theorem normal_closed : IsClosed {X : Lp ℝ 2 P | NormalWave X} :=
  isClosed_eq transformOne_lip.continuous (by fun_prop)

end Kawasaki
