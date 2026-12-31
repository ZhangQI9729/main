import Kawasaki.WickField
import Kawasaki.StationaryPeak

/-! §6, l:integrated-drift (ii), under the L¹ instance of e:wickcont.
The stable case requires no assumption on a cubic term. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ρ : Plane → ℝ} {h : Cutoff ρ} {s a D T : ℝ} {μ : Measure (Little h s)}
    {X : Ω × ℝ → Little h s} {W : Little h s → Little h a}

def WickL1 (μ : Measure (Little h s)) (D : ℝ) (m : ℕ) (W : Little h s → Little h a) :=
  Measurable W ∧ (∀ J, Integrable (fun v => wickField h s a D m J v - W v) μ) ∧
  Tendsto (fun J => ∫ v, ‖wickField h s a D m J v - W v‖ ∂μ) atTop (𝓝 0)

theorem remove_cutoff (hT : 0 ≤ T) (hx : Measurable X)
    (hμ : ∀ t ∈ Set.Icc 0 T, P.map (fun w => X (w,t)) = μ)
    (ν A χ : ℝ) (S : Finset Frequency) (z : Spectrum) (hw : χ = 0 ∨ WickL1 μ D 3 W) :
    Tendsto (fun J => ∫ w, peak (primitive (fun y =>
      cutoffDrift ρ D ν A χ S z J (coeff h s (X y)) -
      driftFunctional h s a ν A χ S z (X y) (W (X y)))) 0 T w ∂P) atTop (𝓝 0) := by
  let F (J : ℕ) (v : Little h s) :=
    cutoffDrift ρ D ν A χ S z J (coeff h s v) - driftFunctional h s a ν A χ S z v (W v)
  have he (J : ℕ) (v : Little h s) :
      F J v = χ * polyPair S (lapCoeff z) (coeff h a (wickField h s a D 3 J v - W v)) := by
    unfold F
    rw [← driftFunctional_cut h s a,driftFunctional_diff]
  rcases hw with h0|hw
  · have hz (J : ℕ) : F J = (fun _ => 0) := funext fun v => by rw [he,h0,zero_mul]
    refine stationary_peak_limit hT hx hμ (f := F) (fun J => by rw [hz]; exact measurable_const)
      (fun J => by rw [hz]; exact integrable_zero _ _ _) ?_
    simp only [hz,abs_zero,integral_zero]; exact tendsto_const_nhds
  have hm (J : ℕ) : Measurable (F J) := by
    rw [funext (he J)]
    exact measurable_const.mul ((polyPair_cont _ _).measurable.comp
      ((continuous_pi (coeff_cont h a)).measurable.comp
        ((wickField_cont _ _ _ _ _ _).measurable.sub hw.1)))
  let C := |χ| * pairingCost a S (lapCoeff z)
  have hu (J : ℕ) (v : Little h s) : |F J v| ≤ C * ‖wickField h s a D 3 J v - W v‖ := by
    unfold C
    rw [he,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (polyPair_le _ _ _ _ _) (abs_nonneg _)
  have hi (J : ℕ) : Integrable (F J) μ :=
    ((hw.2.1 J).norm.const_mul C).mono' (hm J).aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hu J v)
  apply stationary_peak_limit hT hx hμ hm hi
  have ht := hw.2.2.const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun J => ?_) ht
  rw [← integral_const_mul]
  exact integral_mono (hi J).abs ((hw.2.1 J).norm.const_mul _) (hu J)

end Kawasaki
