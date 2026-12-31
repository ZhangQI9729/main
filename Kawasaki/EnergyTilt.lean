import Kawasaki.EnergySlopes

/-! The exact translation of one Gaussian increment, simultaneously in all active modes. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}

open Quadratic Reversal

def stepVariance (σ t : ℝ) (i : RealMode) := t*(σ*rate i)

theorem step_pos (hσ : 0 < σ) (ht : 0 < t) (i : RealMode) :
    0 < stepVariance σ t i := mul_pos ht (mul_pos hσ (rate_pos _))

theorem factor_eq (hσ : 0 < σ) (ht : 0 < t) (p : Phase) (x : Channels) (i : RealMode) :
    shiftFactor (stepVariance σ t i) (-(push p t i)) (x i) =
      exp (-(p i*x i)/(σ*√(rate i)) - t*(p i)^2/(2*σ)) := by
  have hh := rate_pos i
  have hr := Real.sqrt_pos.mpr hh
  rw [shiftFactor,stepVariance,push]
  apply congrArg exp
  rw [show rate i = √(rate i)^2 from (Real.sq_sqrt hh.le).symm]
  rw [Real.sqrt_sq hr.le]
  field_simp
  ring

theorem weight_factor (hσ : 0 < σ) (ht : 0 < t) {S : Finset RealMode} (hS : ∀ i ∉ S, p i = 0)
    (x : Channels) : weightStep σ p t x =
      ∏ i ∈ S, ENNReal.ofReal (shiftFactor (stepVariance σ t i) (-(push p t i)) (x i)) := by
  have he : ‖p‖^2 = ∑ i ∈ S, (p i)^2 := by
    rw [← (phase_square p).tsum_eq]
    exact tsum_eq_sum fun i hi => by simp [hS i hi]
  simp_rw [factor_eq hσ ht]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),← Real.exp_sum,
    weightStep,densityStep,score_eq hS,he,Finset.mul_sum,Finset.sum_div,Finset.sum_sub_distrib]

theorem gaussian_tilt (hσ : 0 < σ) (ht : 0 < t) (hp : Sparse p) :
    (product (stepVariance σ t)).withDensity (weightStep σ p t) =
      (product (stepVariance σ t)).map (fun x => x - push p t) := by
  obtain ⟨S,hS⟩ := hp
  let v := stepVariance σ t
  let f (i : RealMode) (x : ℝ) := x + (-(push p t i))
  let g (i : RealMode) (x : ℝ) := ENNReal.ofReal (shiftFactor (v i) (-(push p t i)) x)
  have hf (i) : Measurable (f i) := measurable_id.add measurable_const
  have hg (i) : Measurable (g i) := (factor_meas _ _).ennreal_ofReal
  haveI : ∀ i, IsProbabilityMeasure ((law (v i)).map (f i)) := fun i =>
    Measure.isProbabilityMeasure_map (hf i).aemeasurable
  have hd (i) : (law (v i)).withDensity (g i) = (law (v i)).map (f i) :=
    real_shift (step_pos hσ ht i) _
  have ha (i) (hi : i ∉ S) (x) : g i x = 1 := by simp [g,push,hS i hi,shiftFactor]
  rw [show weightStep σ p t = _ from funext (weight_factor hσ ht hS)]
  change _ = (product v).map (fun x i => f i (x i))
  rw [product,Measure.infinitePi_map_pi _ hf,finite_change hg hd ha]

end Kawasaki.Energy

