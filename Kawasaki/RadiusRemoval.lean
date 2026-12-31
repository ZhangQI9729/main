import Kawasaki.RadiusResidual
import Kawasaki.RemoveCutoff

/-! l:integrated-drift (ii) from the one-time law and the Wick limit for either real-radius multiplier. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open Wick
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ρ : Plane → ℝ} {H : Cutoff ρ} {s a d ν A χ D T : ℝ} {μ : Measure (Little H (-1))}
    {X : Ω × ℝ → Little H (-1)} {W : Little H (-1) → Little H (-s)}

theorem radius_removal (hT : 0 ≤ T) (hx : Measurable X)
    (hμ : ∀ t ∈ Set.Icc 0 T, P.map (fun w => X (w,t)) = μ)
    (ν A χ : ℝ) (S : Finset Frequency) (z : Spectrum) (sharp : Bool)
    (hw : χ = 0 ∨ WickVersion μ D 3 W ∧ RadiusLimits μ D 3 W) :
    Tendsto (fun J => ∫ w, peak (primitive (fun y =>
      radiusDrift ρ D ν A χ S z sharp J (coeff H (-1) (X y)) -
      driftFunctional H (-1) (-s) ν A χ S z (X y) (W (X y)))) 0 T w ∂P) atTop (𝓝 0) := by
  apply Chaos.tendsto_of_unitRadii
  intro r hr
  let F (i : ℕ) (v : Little H (-1)) :=
    radiusDrift ρ D ν A χ S z sharp (r i) (coeff H (-1) v) -
      driftFunctional H (-1) (-s) ν A χ S z v (W v)
  let G (i : ℕ) := radiusCut H s D 3 sharp (r i)
  have he (i : ℕ) (v : Little H (-1)) :
      F i v = χ * polyPair S (lapCoeff z) (coeff H (-s) (G i v - W v)) := by
    rw [← driftFunctional_diff H (-1) (-s) ν A χ S z v]
    simp only [F,G,driftFunctional,radiusCut,Chaos.powerAt_coeff,radiusDrift]
  rcases hw with h0|⟨hw,hR⟩
  · have hz (i : ℕ) : F i = (fun _ => 0) := funext fun v => by rw [he,h0,zero_mul]
    refine stationary_peak_limit hT hx hμ (f := F) (fun i => by rw [hz]; exact measurable_const)
      (fun i => by rw [hz]; exact integrable_zero _ _ _) ?_
    simp only [hz,abs_zero,integral_zero]; exact tendsto_const_nhds
  have hm (i : ℕ) : Measurable (F i) := by
    rw [funext (he i)]
    exact measurable_const.mul ((polyPair_cont _ _).measurable.comp
      ((continuous_pi (coeff_cont H (-s))).measurable.comp
        ((radius_meas _ _ _ _ _ _).sub hw.meas)))
  let C := |χ| * pairingCost (-s) S (lapCoeff z)
  have hu (i : ℕ) (v : Little H (-1)) : |F i v| ≤ C * ‖G i v - W v‖ := by
    unfold C
    rw [he,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (polyPair_le _ _ _ _ _) (abs_nonneg _)
  have hg (i : ℕ) : Integrable (fun v => G i v - W v) μ :=
    memLp_one_iff_integrable.mp (((hR.1 sharp (r i)).sub hw.moments) 1 (by simp))
  have hi (i : ℕ) : Integrable (F i) μ :=
    ((hg i).norm.const_mul C).mono' (hm i).aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hu i v)
  apply stationary_peak_limit hT hx hμ hm hi
  have ht := (hR.2 sharp r hr 1 le_rfl).const_mul C
  simp only [mul_zero,Real.rpow_one] at ht
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun i => ?_) ht
  rw [← integral_const_mul]
  exact integral_mono (hi i).abs ((hg i).norm.const_mul _) (hu i)

end Kawasaki

