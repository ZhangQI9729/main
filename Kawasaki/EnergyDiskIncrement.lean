import Kawasaki.EnergyZetaBound

/-! Integrable bounds for the Galerkin difference quotients in the two directions. -/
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
variable {Q : Measure (Noise T)} {σ : ℝ}
variable {W : Fin 3 → Paths H T} {h : Window T} {J : Noise T → Trajectory T}

variable {β : Noise T → ℝ → Phase} {ξ : Noise T → ℝ} {hr : 0 < r₀}

theorem diskRun_initial_increment (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (D M A : ℝ) (p q : Phase) (hw : zeroStart ht w) (l : Window T) (u : ℝ) :
    ‖diskRun ht ρ D M ν A χ n (p+u • q) w l - diskRun ht ρ D M ν A χ n p w l‖ ≤
      |u| * (√(fixedFactor ρ D ν A χ T n) * ‖q‖) := by
  have g := (diskRun_solves ht H hn hν hc D M A (p+u • q) hw).controlled_growth
    (diskRun_solves ht H hn hν hc D M A p hw) H hn hν hc.le MemLp.zero (Adds.zero w) l
  rw [add_sub_cancel_left,action_zero,add_zero,norm_smul,Real.norm_eq_abs] at g
  apply le_of_sq_le_sq _ (by positivity)
  refine g.trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by unfold fixedFactor; positivity)]
  ring

theorem diskRun_noise_increment (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (D M A : ℝ) (p : Phase) (hw : zeroStart ht w) (hb : MemLp b 2 (timeLaw T))
    (hK : 0 ≤ K) (g : ∀ t, ‖b t‖ ≤ K) (l : Window T) (u : ℝ) :
    ‖diskRun ht ρ D M ν A χ n p (w+u • integratedSignal ht b) l - diskRun ht ρ D M ν A χ n p w l‖ ≤
      |u| * (√(fixedFactor ρ D ν A χ T n * T) * K) := by
  have he := (integratedSignal_adds ht hb w).scale u
  have hv : zeroStart ht (w+u • integratedSignal ht b) :=
    fun i => by rw [Pi.add_apply,ContinuousMap.add_apply,hw i,he.start ht,add_zero]
  have hi : MemLp (u • b) 2 (timeLaw T) := hb.const_smul u
  have hh := (diskRun_solves ht H hn hν hc D M A p hv).controlled_growth
    (diskRun_solves ht H hn hν hc D M A p hw) H hn hν hc.le hi he l
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hh
  have hg : action l (u • b) ≤ T*(|u| * K)^2 :=
    (action_le l.property.1 (hi.mono_measure (time_le l.property.2)) (K := |u| * K) (fun t _ => by
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (g t) (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right l.property.2 (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  have hf : 0 ≤ fixedFactor ρ D ν A χ T n := (exp_pos _).le
  refine (hh.trans (mul_le_mul_of_nonneg_left hg hf)).trans_eq ?_
  rw [mul_pow |u| (√_ * K),mul_pow (√_),Real.sq_sqrt (by positivity)]
  ring

end Kawasaki.Energy

