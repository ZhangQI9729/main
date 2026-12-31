import Kawasaki.EnergyProjectedShift

/-! Testing a projected equation on its own finite-dimensional state space. -/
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

def bandWork (ht : 0 ≤ T) (ρ : Plane → ℝ) (n : ℕ) (X : Trajectory T)
    (Y : RealMode → ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ cut (2*n), 2*(component ρ n (unfoldPath ht X t) i / rate i)*Y i t

theorem band_light_rate (ht : 0 ≤ T) (ρ : Plane → ℝ) (hb : ∀ t, InBand n (X t))
    {Y : RealMode → ℝ → ℝ} (he : ∀ i ∈ cut n, Changes T
      (fun t => amplitudes (unfoldPath ht X t) i) (Y i)) (i : RealMode) :
    Changes T (fun t => filterMode ρ n i*((unfoldPath ht X t) i)^2)
      (fun t => 2*(component ρ n (unfoldPath ht X t) i/rate i)*Y i t) := by
  by_cases hi : i ∈ cut n
  · have hh := ((he i hi).square ht (rate i)).scale (filterMode ρ n i)
    convert hh using 1
    · funext t
      rw [amplitudes,mul_pow,sq_sqrt (rate_pos i).le,mul_div_cancel_left₀ _ (rate_pos i).ne']
    funext t
    rw [component,row,spectrum_read]; ring
  have hh (t) : unfoldPath ht X t i = 0 := hb (DPath.point ht t) i hi
  simp only [component,row,spectrum_read,amplitudes,hh,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,zero_div,zero_mul]
  exact Changes.const _ _

theorem band_balance (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hb : ∀ t, InBand n (X t))
    {Y : RealMode → ℝ → ℝ} (he : ∀ i ∈ cut n, Changes T
      (fun t => amplitudes (unfoldPath ht X t) i) (Y i)) :
    Changes T (fun t => ‖unfoldPath ht X t‖^2) (bandWork ht ρ n X Y) := by
  have hh : (fun t => ‖unfoldPath ht X t‖^2) =
      fun t => light ρ n (unfoldPath ht X t) :=
    funext fun t => ((hb (DPath.point ht t)).light_eq H hn le_rfl).symm
  rw [hh]
  exact Changes.sum (cut (2*n)) (band_light_rate ht ρ hb he)

theorem ProjectedShift.cube (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (H : Cutoff ρ) (hn : 0 < n) (i : RealMode) (t : ℝ) :
    sharpCube ρ D M n i (unfoldPath ht (X+diskPath n Z) t) =
      cubicAt ρ (matched ρ D n) M (2*n) i (unfoldPath ht X t + unfoldPath ht (diskPath n Z) t) :=
  sharpCube_eq H hn ((hx.band (DPath.point ht t)).add (diskPhase_band _ _)) D M i

end Kawasaki.Energy

