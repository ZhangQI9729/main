import Kawasaki.EnergyControlledModes

/-! The forcing term in the H⁻¹ balance costs the squared Cameron–Martin norm. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
variable {k : Frequency} {j m : ℕ} {U : Spectrum}
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}
variable {r₀ : ℝ} {S : Set ℝ}
variable {z : Phase} {v : Noise T} {l : Window T}
variable {b : ℝ → Phase}


def controlWork (n : ℕ) (p r : Phase) := ∑ i ∈ cut (2*n), 2*p i*r i

theorem controlWork_le (n : ℕ) (p r : Phase) :
    controlWork n p r ≤ ‖p‖^2 + ‖r‖^2 := by
  rw [← (phase_square p).tsum_eq,← (phase_square r).tsum_eq]
  refine le_trans ?_ (add_le_add
    ((phase_square p).summable.sum_le_tsum (cut (2*n)) (fun _ _ => sq_nonneg _))
    ((phase_square r).summable.sum_le_tsum (cut (2*n)) (fun _ _ => sq_nonneg _)))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (p i - r i)]

theorem controlWork_mode (H : Cutoff ρ) (hn : 0 < n) (hp : InBand n p)
    (r : Phase) (i : RealMode) :
    2*(component ρ n p i / rate i) * amplitudes r i = 2*p i*r i := by
  rw [component,hp.row_eq H hn le_rfl,amplitudes,amplitudes]
  have := rate_pos i
  field_simp
  ring_nf
  rw [sq_sqrt this.le]
  ring

theorem Galerkin.controlled_balance (hx : Galerkin ht ρ D M ν A χ n p v X)
    (hy : Galerkin ht ρ D M ν A χ n q w Y)
    (H : Cutoff ρ) (hn : 0 < n) (hb : MemLp b 2 (timeLaw T)) (hw : Adds w v b) :
    Changes T (fun t => ‖unfoldPath ht (X-Y) t‖^2)
      (fun t => linearWork ρ ν A n (unfoldPath ht (X-Y) t) +
        crossWork ρ (matched ρ D n) M χ n (2*n) (unfoldPath ht X t) (unfoldPath ht Y t) +
        controlWork n (unfoldPath ht (X-Y) t) (b t)) := by
  have hh (t) : InBand n ((X-Y) t) := (hx.band t).sub (hy.band t)
  have he := band_balance ht H hn hh (fun _ hi => hx.driven_diff hy H hn hb hw hi)
  convert he using 1
  funext t
  have hx' : InBand n (unfoldPath ht X t) := hx.band _
  have hy' : InBand n (unfoldPath ht Y t) := hy.band _
  rw [linearWork,crossWork,controlWork,bandWork,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [mul_add,unfold_sub,controlWork_mode H hn (hx'.sub hy'),driveSpeed,driveSpeed,
    sharpCube_eq H hn hx',sharpCube_eq H hn hy',sub_linear]
  have hi := rate_pos i
  field_simp
  ring

end Kawasaki.Energy

