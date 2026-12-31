import Kawasaki.EnergySubRate

/-! Exact low-mode balance for two solutions driven by the same enhancement. -/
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

theorem Changes.sub {u v f g : ℝ → ℝ} (h : Changes T u f) (h' : Changes T v g) :
    Changes T (fun t => u t - v t) (fun t => f t - g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (h'.scale (-1))

def twinWork (ht : 0 ≤ T) (M χ : ℝ) (W : Fin 3 → Paths H T)
    (m : ℕ) (X Y : Trajectory T) (t : ℝ) :=
  -2*χ*∑ i ∈ cut (2*m), component ρ m (unfoldPath ht (X-Y) t) i *
    (shiftedDrift ht M W i X t - shiftedDrift ht M W i Y t)

theorem EnhancedEquation.twin_mode (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hy : EnhancedEquation ht M ν A χ q Z W Y) (m : ℕ) (i : RealMode) :
    Changes T (fun t => filterMode ρ m i*((unfoldPath ht (X-Y) t) i)^2)
      (fun t => 2*(component ρ m (unfoldPath ht (X-Y) t) i/rate i)*
        (shiftRate ht M ν A χ W X Z i t - shiftRate ht M ν A χ W Y Z i t)) := by
  have hg : Changes T (fun t => amplitudes (unfoldPath ht (X-Y) t) i)
      (fun t => shiftRate ht M ν A χ W X Z i t - shiftRate ht M ν A χ W Y Z i t) := by
    simpa only [unfold_sub,sub_amp] using (hx.mode_rate i).sub (hy.mode_rate i)
  have he := (hg.square ht (rate i)).scale (filterMode ρ m i)
  convert he using 1
  · funext t
    rw [amplitudes,mul_pow,sq_sqrt (rate_pos i).le,mul_div_cancel_left₀ _ (rate_pos i).ne']
  funext t
  rw [component,row,spectrum_read]; ring

theorem EnhancedEquation.twin_balance (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hy : EnhancedEquation ht M ν A χ q Z W Y) (m : ℕ) :
    Changes T (fun t => light ρ m (unfoldPath ht (X-Y) t))
      (fun t => linearWork ρ ν A m (unfoldPath ht (X-Y) t)+twinWork ht M χ W m X Y t) := by
  have he := Changes.sum (cut (2*m)) (hx.twin_mode hy m)
  convert he using 1
  funext t
  rw [linearWork,twinWork,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shiftRate,shiftRate,unfold_sub,sub_linear]
  have hi := rate_pos i
  field_simp
  ring

end Kawasaki.Energy

