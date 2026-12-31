import Kawasaki.EnergyBandEnergy

/-! Using the exact sharp Wick constant in the grid inequalities. Only the scalar variance is matched. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

theorem smoothVariance_one_pos (H : Cutoff ρ) (hn : 0 < n) :
    0 < smoothVariance ρ 1 n := by
  have he : freqLen (1,0) = 1 := by norm_num [freqLen]
  have hi : freqLen (1,0) ≤ n := by rw [he]; exact_mod_cast hn
  apply Finset.sum_pos'
  · intro k _
    have hu := omega_nonneg k
    unfold freeVariance
    split <;> positivity
  refine ⟨(1,0),freqBox_mono (show n ≤ 2*n by omega)
    (mem_freqBox.mpr (inBox_of_freqLen hi)),?_⟩
  rw [H.one (by positivity : 0 < (n:ℝ)) hi,freeVariance,if_neg (by decide),omega_len,he]
  positivity

theorem smoothVariance_scale (ρ : Plane → ℝ) (n : ℕ) (D : ℝ) :
    smoothVariance ρ D n = D⁻¹ * smoothVariance ρ 1 n := by
  unfold smoothVariance
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold freeVariance
  split
  · ring
  rw [mul_inv,one_mul]
  ring

def matched (ρ : Plane → ℝ) (D : ℝ) (n : ℕ) :=
  smoothVariance ρ 1 (2*n) / Chaos.variance ρ D true n

theorem matched_eq (H : Cutoff ρ) (hn : 0 < n) (D : ℝ) :
    smoothVariance ρ (matched ρ D n) (2*n) = Chaos.variance ρ D true n := by
  rw [matched,smoothVariance_scale,inv_div,div_mul_cancel₀ _
    (smoothVariance_one_pos H (by omega : 0 < 2*n)).ne']

theorem disk_lowPass (H : Cutoff ρ) (hn : 0 < n) (M : ℝ) (p : Phase) :
    lowPass ρ (↑(2*n:ℕ)) (spectrum M (diskPhase n p)) =
      Chaos.truncation ρ true n (spectrum M p) := by
  apply fourierT_injective
  rw [sharp_fourier,(diskPhase_band n p).lowPass H (by omega) (by omega)]

theorem disk_power (H : Cutoff ρ) (hn : 0 < n) (D M : ℝ) (j : ℕ) (p : Phase) :
    wickApprox ρ (matched ρ D n) j (2*n) (spectrum M (diskPhase n p)) =
      fourierT (Chaos.wickPoly ρ D j true n (spectrum M p)) := by
  rw [wickApprox,cutoffWick,matched_eq H hn,disk_lowPass H hn]
  rfl

end Kawasaki.Energy

