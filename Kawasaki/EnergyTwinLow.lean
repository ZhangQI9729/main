import Kawasaki.EnergyTwinCost

/-! The low-frequency inequality with the full gradient coefficient and its left-hand limit. -/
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

def lowMass (ht : 0 ≤ T) (ρ : Plane → ℝ) (ν : ℝ) (m : ℕ) (X : Trajectory T) (s : ℝ) :=
  light ρ m (unfoldPath ht X s) +
    ν*accum (fun t => gradAt ρ m (unfoldPath ht X t)) s

theorem FiniteEnergy.lowMass_limit (hx : FiniteEnergy ht ρ χ X) (H : Cutoff ρ) (ν : ℝ)
    (hs : s ≤ T) :
    Tendsto (fun m => lowMass ht ρ ν m X s)
      atTop (𝓝 (‖unfoldPath ht X s‖^2 + ν*gradTime ht X s)) := by
  have ha := hx.1.filter_mono (ae_mono (time_le hs))
  have hg : Tendsto (fun m => ∫ t, gradAt ρ m (unfoldPath ht X t) ∂timeLaw s)
      atTop (𝓝 (gradTime ht X s)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun m =>
      ((gradAt_cont ρ m).comp (unfold_cont ht X)).aestronglyMeasurable)
      (hx.2.1.mono_measure (time_le hs)) ?_ (ha.mono fun _ hh => hh.grad_limit H)
    intro m
    filter_upwards [ha] with t hh
    rw [Real.norm_of_nonneg (show 0 ≤ gradAt ρ m (unfoldPath ht X t) from grad_nn _ _)]
    exact hh.grad_le H _
  exact (light_limit H _).add (hg.const_mul ν)

def twinSpeed (ht : 0 ≤ T) (M ν A χ : ℝ) (W : Fin 3 → Paths H T) (m : ℕ)
    (X Y : Trajectory T) (t : ℝ) :=
  linearWork ρ ν A m (unfoldPath ht (X-Y) t) + twinWork ht M χ W m X Y t +
    ν*gradAt ρ m (unfoldPath ht (X-Y) t)

theorem EnhancedEquation.twin_change (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hy : EnhancedEquation ht M ν A χ q Z W Y) (m : ℕ) :
    Changes T (lowMass ht ρ ν m (X-Y)) (twinSpeed ht M ν A χ W m X Y) :=
  (hx.twin_balance hy m).add ((Changes.primitive
    (time_int ((gradAt_cont ρ m).comp (unfold_cont ht (X-Y))) T)).scale ν)

theorem EnhancedEquation.twin_le (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hy : EnhancedEquation ht M ν A χ q Z W Y) (hd : Dual ρ C) (hn : 0 < ν)
    (hc : 0 ≤ χ) (hm : 0 < m) (h : 2*m ≤ n) (hz : ∀ s, NoiseBound ρ D M U n (Z s)) :
    ∀ᵐ t ∂timeLaw T, twinSpeed ht M ν A χ W m X Y t ≤
      twinGrowth ht (differenceFactor C ν A χ U) X Y t +
      twinCost ht ν χ D M W m n X Y Z t := by
  filter_upwards [hx.energy.1,hy.energy.1] with t hp hq
  have hg : gamma ρ n (unfoldPath ht X t) (unfoldPath ht Y t) ≤
      4*(gradFull (unfoldPath ht X t)+gradFull (unfoldPath ht Y t)) :=
    mul_le_mul_of_nonneg_left (add_le_add (hp.grad_le H n) (hq.grad_le H n)) (by norm_num)
  have hh : NoiseBound ρ D M U n (unfoldPath ht Z t) := hz (DPath.point ht t)
  have hu := hd.work_difference H hn hc hm h hh hg A
  have hv := twinWork_le ht D M hc W m n X Y Z t
  have he := mul_le_mul_of_nonneg_right (noiseRate_bound hn C A χ U
    (add_nonneg (show 0 ≤ gradFull (unfoldPath ht X t) from tsum_nonneg (modeCost_nn _))
      (show 0 ≤ gradFull (unfoldPath ht Y t) from tsum_nonneg (modeCost_nn _))))
      (sq_nonneg ‖unfoldPath ht X t - unfoldPath ht Y t‖)
  simp only [twinSpeed,twinGrowth,twinCost,dissipDiff,unfold_sub]
  linarith only [hu,hv,he]

end Kawasaki.Energy

