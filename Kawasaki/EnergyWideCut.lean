import Kawasaki.EnergyGalerkinExistence

/-! All modes of a sharp cubic lie within a larger testing disk, on which the smooth filter acts as the identity. -/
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

def diskBlock (H : Cutoff ρ) (D M : ℝ) (m n : ℕ) (p : Phase) : Rough H :=
  Chaos.power H roughOrder D m true n (spectrum M p)

def wide (n : ℕ) := 12*n
def wideD (ρ : Plane → ℝ) (D : ℝ) (n : ℕ) :=
  smoothVariance ρ 1 (wide n) / Chaos.variance ρ D true n

theorem wide_pos (hn : 0 < n) : 0 < wide n := by unfold wide; omega

theorem wide_le (n : ℕ) : n ≤ wide n := by unfold wide; omega

theorem wide_limit : Tendsto wide atTop atTop := tendsto_atTop_mono wide_le tendsto_id

theorem wide_var (H : Cutoff ρ) (hn : 0 < n) (D : ℝ) :
    smoothVariance ρ (wideD ρ D n) (wide n) = Chaos.variance ρ D true n := by
  rw [wideD,smoothVariance_scale,inv_div,div_mul_cancel₀ _
    (smoothVariance_one_pos H (wide_pos hn)).ne']

theorem block_field (H : Cutoff ρ) (D M : ℝ) (n : ℕ) (p : Phase) :
    data (diskBlock H D M 1 n p) = spectrum M (diskPhase n p) := by
  rw [diskBlock,data,Chaos.power_coeff]
  exact sharp_fourier ρ n M p

theorem block_real (H : Cutoff ρ) (D M : ℝ) (n : ℕ) (p : Phase) :
    RealAt M (diskBlock H D M 1 n p) := by
  unfold RealAt
  rw [block_field]
  exact ⟨spectrum_mean _ _,spectrum_real _ _⟩

theorem block_loc (H : Cutoff ρ) (D M : ℝ) (n : ℕ) (p : Phase) :
    loc (diskBlock H D M 1 n p) = diskPhase n p :=
  (spectrum_embed M).injective ((loc_spec (block_real H D M n p)).trans (block_field H D M n p))

theorem block_wick (H : Cutoff ρ) (hn : 0 < n) (D M : ℝ) (m : ℕ) (p : Phase) :
    wickAt (wideD ρ D n) m (wide n) (diskBlock H D M 1 n p) = diskBlock H D M m n p := by
  have hs : lowPass ρ (wide n) (spectrum M (diskPhase n p)) =
      Chaos.truncation ρ true n (spectrum M p) :=
    fourierT_injective (((diskPhase_band n p).lowPass H (wide_pos hn) (wide_le n) M).trans
      (sharp_fourier ρ n M p).symm)
  apply coeff_injective H roughOrder
  rw [wickAt,wickField_coeff,lower_coeff,← data,block_field,wickApprox,cutoffWick,hs,wide_var H hn]
  exact (Chaos.power_coeff _ _ _ _ _ _ _).symm

end Kawasaki.Energy

