import Kawasaki.EnergyKernel

/-! The kernels preserve bounded continuous functions. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction

theorem law_ext {μ η : Measure Phase} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (he : ∀ f : Phase →ᵇ ℝ, (∫ x, f x ∂μ) = ∫ x, f x ∂η) : μ = η := by
  have h : (⟨μ,inferInstance⟩ : FiniteMeasure Phase) = ⟨η,inferInstance⟩ :=
    FiniteMeasure.ext_of_forall_integral_eq he
  exact congrArg (fun m : FiniteMeasure Phase => (m : Measure Phase)) h

namespace Evolution
variable (E : Evolution H M D ν A χ σ T)

theorem feller (f : Phase →ᵇ ℝ) :
    Continuous (fun x => ∫ y, f y ∂E.transition x) := by
  simp_rw [E.test f.continuous.measurable]
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖) _ _ (integrable_const _)
  · filter_upwards [E.works] with w hw
    exact (f.continuous.comp (E.G.last_cont E.N hw)).tendsto x
  · exact Eventually.of_forall fun y =>
      (f.continuous.measurable.comp (E.finish_meas y)).aestronglyMeasurable
  exact Eventually.of_forall fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _

def applyTest (f : Phase →ᵇ ℝ) : Phase →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (E.feller f) ‖f‖ fun x => by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := E.transition x) (ae_of_all _ f.norm_coe_le_norm)

theorem apply_eq (f : Phase →ᵇ ℝ) (x : Phase) :
    E.applyTest f x = ∫ w, f (E.finish x w) ∂E.Q :=
  E.test f.continuous.measurable x

theorem comp_eq {s : ℝ} (F : Evolution H M D ν A χ σ s) (f : Phase →ᵇ ℝ) (x : Phase) :
    (∫ z, f z ∂(E.transition ∘ₖ F.transition) x) = F.applyTest (E.applyTest f) x :=
  Kernel.integral_comp (f.integrable _)

end Evolution
end Kawasaki.Energy

