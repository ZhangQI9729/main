import Kawasaki.FisherModes
import Kawasaki.ModeInverse

/-! The affine space H⁻¹_M in homogeneous real Fourier coordinates.
An element x has nonconstant coefficients √ωᵢ xᵢ and constant mode M. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode

abbrev Phase := lp (fun _ : RealMode => ℝ) 2

variable {u v : Spectrum} {x y : Phase} {i : RealMode} {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}

instance phase_measurable : MeasurableSpace Phase := borel _
instance phase_borel : BorelSpace Phase := ⟨rfl⟩

def axis (i : RealMode) (r : ℝ) : Phase := lp.single 2 i r

theorem axis_cont (i : RealMode) : Continuous (axis i) := (lp.isometry_single (E := fun _ : RealMode => ℝ) (p := 2) i).continuous

theorem axis_same (i : RealMode) (r : ℝ) : axis i r i = r := lp.single_apply_self _ _ _

theorem axis_other {i j : RealMode} (h : j ≠ i) (r : ℝ) : axis i r j = 0 :=
  lp.single_apply_ne _ _ _ h

theorem phase_sum (x : Phase) : HasSum (fun i => axis i (x i)) x :=
  lp.hasSum_single (by norm_num) x

instance phase_countable : SecondCountableTopology Phase := by
  let f (S : Finset RealMode) (z : RealMode → ℝ) := ∑ i ∈ S, axis i (z i)
  have hs : TopologicalSpace.IsSeparable (⋃ S, range (f S)) :=
    TopologicalSpace.isSeparable_iUnion.mpr fun _ => TopologicalSpace.isSeparable_range
      (continuous_finset_sum _ fun i _ => (axis_cont i).comp (continuous_apply i))
  have hd : Dense (⋃ S, range (f S)) := by
    intro x
    apply mem_closure_of_tendsto (phase_sum x)
    exact Eventually.of_forall fun S => mem_iUnion.mpr ⟨S,x,rfl⟩
  haveI : TopologicalSpace.SeparableSpace Phase :=
    TopologicalSpace.isSeparable_univ_iff.mp (hd.closure_eq ▸ hs.closure)
  infer_instance

theorem phase_eval (i : RealMode) : Continuous (fun x : Phase => x i) :=
  (continuous_apply i).comp lp.uniformContinuous_coe.continuous

theorem phase_square (x : Phase) : HasSum (fun i => (x i)^2) (‖x‖^2) := by
  have he := (Memℓp.summable (by norm_num) (lp.memℓp x)).hasSum
  rw [← lp.norm_rpow_eq_tsum (by norm_num) x] at he
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_eq_abs,sq_abs,abs_norm] using he

theorem rate_one (i : RealMode) : 1 ≤ rate i := by
  apply le_trans _ (lowest_omega i.1.nonzero)
  nlinarith [Real.two_le_pi]

def amplitudes (x : Phase) (i : RealMode) := √(rate i) * x i
def spectrum (M : ℝ) (x : Phase) := assemble M (amplitudes x)

theorem amplitudes_cont : Continuous amplitudes :=
  continuous_pi fun i => continuous_const.mul (phase_eval i)

theorem amplitudes_inj : Function.Injective amplitudes := by
  intro x y h
  exact lp.ext (funext fun i => mul_left_cancel₀ (sqrt_pos.mpr (rate_pos i)).ne' (congrFun h i))

theorem amplitudes_embed : MeasurableEmbedding amplitudes :=
  amplitudes_cont.measurable.measurableEmbedding amplitudes_inj

theorem spectrum_cont (M : ℝ) : Continuous (spectrum M) :=
  assemble_cont.comp (continuous_const.prodMk amplitudes_cont)

theorem spectrum_real (M : ℝ) (x : Phase) : RealSpectrum (spectrum M x) := assemble_real _ _

theorem spectrum_mean (M : ℝ) (x : Phase) : spectrum M x 0 = M := assemble_zero _ _

theorem spectrum_read (M : ℝ) (x : Phase) : read (spectrum M x) = amplitudes x :=
  read_assemble _ _

def state : Spectrum → Phase := amplitudes_embed.invFun ∘ read

theorem state_meas : Measurable state := amplitudes_embed.measurable_invFun.comp read_meas

theorem state_spectrum (M : ℝ) (x : Phase) : state (spectrum M x) = x := by
  rw [state,Function.comp_apply,spectrum_read]
  exact amplitudes_embed.leftInverse_invFun x

theorem spectrum_embed (M : ℝ) : MeasurableEmbedding (spectrum M) :=
  (spectrum_cont M).measurable.measurableEmbedding
    (Function.LeftInverse.injective (state_spectrum M))

end Kawasaki.Energy
