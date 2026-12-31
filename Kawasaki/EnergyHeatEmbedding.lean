import Kawasaki.EnergyHeatSpectrum

/-! The H² to little C^{1/2} embedding with constants uniform in the spectral projection. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
open Finset
variable {k : Frequency} {j m : ℕ} {U : Spectrum}

def halfCost := 8 * √(∑' k : Frequency, 1/(1+freqLen k)^3)

theorem halfCost_nn : 0 ≤ halfCost := by unfold halfCost; positivity

theorem half_sum_bound (n : ℕ) (p : Phase) :
    (∑ k ∈ disk n, 8 * (√(1/(1+freqLen k)^3) * (omega k*‖spectrum 0 p k‖))) ≤
      halfCost * √(highSq n p) := by
  rw [← mul_sum,halfCost,mul_assoc,highSq_spectral]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Real.sum_mul_le_sqrt_mul_sqrt (disk n) _ _).trans
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply sqrt_le_sqrt
  refine le_trans ?_ (summable_plane_decay.sum_le_tsum (disk n) (fun k _ => ?_))
  · exact sum_le_sum fun k _ => (sq_sqrt (by have := freqLen_nonneg k; positivity)).le
  have := freqLen_nonneg k
  positivity

theorem InBand.half_bound (hp : InBand n p) (H : Cutoff ρ) :
    BesovBound ρ (1/2) (spectrum 0 p) (halfCost * √(highSq n p)) := by
  intro j
  unfold blockSize
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_pos _ _).le).trans
  rw [mul_sum]
  let S := freqBox (2^(j+1))
  let f (k : Frequency) := 8 * (√(1/(1+freqLen k)^3) * (omega k*‖spectrum 0 p k‖))
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (s := S.filter (· ∈ disk n)) (t := disk n)
    (f := f) (fun _ h => (mem_filter.mp h).2) (fun k _ _ => by unfold f; have := omega_nonneg k; positivity)).trans
    (half_sum_bound n p))
  rw [sum_filter]
  apply sum_le_sum
  intro k _
  dsimp only
  by_cases hk : k ∈ disk n
  · rw [if_pos hk,norm_smul,charT_norm,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
    exact embed_weight H j k p
  simp [norm_smul,hk,hp.off 0 (fun h => hk (mem_disk.mpr h))]

end Kawasaki.Energy

