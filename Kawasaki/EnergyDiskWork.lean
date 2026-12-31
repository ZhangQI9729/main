import Kawasaki.EnergyWideCubic

/-! The work of the difference between a Galerkin trajectory and a projected reference field. -/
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

def diskSpeed (D M ν A χ : ℝ) (n : ℕ) (p q : Phase) (g : Rough H) (i : RealMode) :=
  velocity ν A χ i (diskBlock H D M 1 n p) (diskBlock H D M 3 n p) -
  velocity ν A χ i (diskBlock H D M 1 n q) g

theorem block_mode (H : Cutoff ρ) (D M : ℝ) (hi : i ∈ cut n) (p : Phase) :
    Comparison.mode i (diskBlock H D M 1 n p) = amplitudes p i := by
  rw [loc_mode,block_loc,diskPhase_keep hi]
  rfl

theorem diskSpeed_eq (D M ν A χ : ℝ) (hi : i ∈ cut n) (p q : Phase) (g : Rough H) :
    diskSpeed D M ν A χ n p q g i =
      (linearPart ν A i p - χ*rate i*sharpCube ρ D M n i p) -
      (linearPart ν A i q - χ*rate i*Comparison.mode i g) := by
  rw [diskSpeed,velocity_mode,velocity_mode,block_mode H D M hi,block_mode H D M hi,
    block_cube_mode]
  rfl

theorem disk_work_eq (ht : 0 ≤ T) (hn : 0 < n) (D M ν A χ : ℝ)
    (hx : ∀ s, InBand n (X s)) (Y : Trajectory T) (Q : ℝ → Rough H) (t : ℝ) :
    bandWork ht ρ n (X-diskPath n Y) (fun i u =>
      diskSpeed D M ν A χ n (unfoldPath ht X u) (unfoldPath ht Y u) (Q u) i) t =
      2*work ν A χ (wide n)
        (diskBlock H D M 1 n (unfoldPath ht X t)) (diskBlock H D M 1 n (unfoldPath ht Y t))
        (diskBlock H D M 3 n (unfoldPath ht X t)) (Q t) := by
  let p := unfoldPath ht X t
  let q := unfoldPath ht Y t
  let v := p - diskPhase n q
  have hp : InBand n p := hx _
  have hv : InBand n v := hp.sub (diskPhase_band n q)
  have he : loc (diskBlock H D M 1 n p - diskBlock H D M 1 n q) = v := by
    rw [loc_sub,block_loc,block_loc,hp.disk_eq]
  have hh : component ρ n (unfoldPath ht (X-diskPath n Y) t) = amplitudes v :=
    hv.row_eq H hn le_rfl _
  rw [bandWork,work,Finset.mul_sum]
  refine (Finset.sum_subset (cut_subset (Nat.mul_le_mul_left 2 (wide_le n))) ?_).trans ?_
  · intro i _ hi
    rw [hh,amplitudes,hv i (fun h => hi (cut_subset (by omega : n ≤ 2*n) h))]
    ring
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hh,project_mode,he]
  by_cases hi : i ∈ cut n
  · rw [filterMode,H.one (show 0 < ((wide n):ℝ) by exact_mod_cast wide_pos hn)
      (mem_cut.mp (cut_subset (wide_le n) hi)),one_mul,one_mul,amplitudes,diskSpeed]
    ring
  rw [amplitudes,hv i hi]
  ring

end Kawasaki.Energy

