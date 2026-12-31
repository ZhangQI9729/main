import Kawasaki.EnergyBandBalance

/-! Exact single-solution and difference balances, with no truncation error on retained modes. -/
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

theorem ProjectedShift.balance (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (H : Cutoff ρ) (hn : 0 < n) :
    Changes T (fun t => ‖unfoldPath ht X t‖^2)
      (fun t => linearWork ρ ν A n (unfoldPath ht X t) +
        projectedWork ρ A χ (matched ρ D n) M n (2*n)
          (unfoldPath ht X t) (unfoldPath ht (diskPath n Z) t)) := by
  have he := band_balance ht H hn hx.band hx.equation
  convert he using 1
  funext t
  rw [linearWork,projectedWork,bandWork,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [galSpeed,hx.cube H hn]
  have hi := rate_pos i
  field_simp
  ring

theorem ProjectedShift.pair_balance (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (hy : ProjectedShift ht ρ D M ν A χ n q Z Y) (H : Cutoff ρ) (hn : 0 < n) :
    Changes T (fun t => ‖unfoldPath ht (X-Y) t‖^2)
      (fun t => linearWork ρ ν A n (unfoldPath ht (X-Y) t) +
        crossWork ρ (matched ρ D n) M χ n (2*n)
          (unfoldPath ht X t + unfoldPath ht (diskPath n Z) t)
          (unfoldPath ht Y t + unfoldPath ht (diskPath n Z) t)) := by
  have hb (t) : InBand n ((X-Y) t) := (hx.band t).sub (hy.band t)
  have hm (i) (hi : i ∈ cut n) :
      Changes T (fun t => amplitudes (unfoldPath ht (X-Y) t) i)
        (fun t => galSpeed ht ρ D M ν A χ n X (diskPath n Z) i t -
          galSpeed ht ρ D M ν A χ n Y (diskPath n Z) i t) := by
    simpa only [unfold_sub,sub_amp] using (hx.equation i hi).sub (hy.equation i hi)
  have he := band_balance ht H hn hb hm
  convert he using 1
  funext t
  rw [linearWork,crossWork,bandWork,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [galSpeed,galSpeed,hx.cube H hn,hy.cube H hn,unfold_sub,sub_linear,add_sub_add_right_eq_sub]
  have hi := rate_pos i
  field_simp
  ring

end Kawasaki.Energy

