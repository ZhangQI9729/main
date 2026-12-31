import Kawasaki.EnergyDiskObservation

/-! A deterministic, uniform-in-time comparison estimate for Galerkin and sharp projections of solutions. -/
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

def diskBudget (ht : 0 ≤ T) (H : Cutoff ρ) (C D M ν A χ : ℝ) (n : ℕ) (Y : Trajectory T) :=
  accum (fun t => diskRate H C D M ν A χ n (unfoldPath ht Y t)) T

def diskDefect (ht : 0 ≤ T) (D M : ℝ) (n : ℕ) (Y : Trajectory T) (Q : ℝ → Rough H) :=
  accum (fun t => diskError D M n (unfoldPath ht Y t) (Q t)) T

theorem diskBlock_cont (H : Cutoff ρ) (D M : ℝ) (m n : ℕ) :
    Continuous (diskBlock H D M m n) :=
  (Chaos.power_cont H _ _ _ _ _).comp (spectrum_cont M)

theorem diskError_int (ht : 0 ≤ T) (hn : 0 < n) (D M : ℝ) (Y : Trajectory T)
    (hq : MemLp Q 8 (timeLaw T)) :
    Integrable (fun t => diskError D M n (unfoldPath ht Y t) (Q t)) (timeLaw T) :=
  two_pow ((approx_lp (wide_pos hn) hq).sub
    (time_cont_lp ((diskBlock_cont H D M 3 n).comp (unfold_cont ht Y)).continuousOn T))

theorem Galerkin.disk_stability (hx : Galerkin ht ρ D M ν A χ n p w X)
    (h₀ : X ⟨0,le_rfl,ht⟩ = diskPath n Y ⟨0,le_rfl,ht⟩)
    (hq : MemLp Q 8 (timeLaw T)) (hr : ∀ᵐ t ∂timeLaw T, RealSpectrum (data (Q t)))
    (h : ∀ i ∈ cut n, Changes T (fun t => amplitudes (unfoldPath ht (X-diskPath n Y) t) i)
      (fun t => diskSpeed D M ν A χ n (unfoldPath ht X t) (unfoldPath ht Y t) (Q t) i))
    (hd : Dual ρ C) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 < χ) (s : Window T) :
    ‖(X-diskPath n Y) s‖^2 ≤ exp (diskBudget ht H C D M ν A χ n Y) *
      (2*residualCost C ν χ * diskDefect ht D M n Y Q) := by
  have hb (t) : InBand n ((X-diskPath n Y) t) := (hx.band t).sub (diskPhase_band _ _)
  have he := band_balance ht H hn hb h
  let K := 2*residualCost C ν χ
  have hk : 0 ≤ K := mul_nonneg (by norm_num) (residualCost_nn C χ hν)
  have hg := time_int ((diskRate_cont H C D M ν A χ n).comp (unfold_cont ht Y)) T
  have hj := (diskError_int ht hn D M Y hq).const_mul K
  have hg' (t) := diskRate_nn H hν C D M A χ n (unfoldPath ht Y t)
  have hj' (t) : 0 ≤ K*diskError D M n (unfoldPath ht Y t) (Q t) :=
    mul_nonneg hk (sq_nonneg _)
  have ha := (he.restrict s.property.2).gronwall s.property.1
    (hg.mono_measure (time_le s.property.2)) hg' (hj.mono_measure (time_le s.property.2)) hj' (by
      filter_upwards [hr.filter_mono (ae_mono (time_le s.property.2))] with t ht'
      rw [disk_work_eq ht hn D M ν A χ hx.band Y Q t]
      exact hd.disk_residual hn hν hc (hx.band _) ht' D M A _)
  rw [unfold_eq,unfold_at ht (X-diskPath n Y) (left_mem_Icc.mpr ht),
    ContinuousMap.sub_apply,ContinuousMap.sub_apply,h₀,
    sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at ha
  apply ha.trans
  have hu := accum_le hj hj' s.property.2
  unfold accum at hu
  rw [integral_const_mul (μ := timeLaw T)] at hu
  exact mul_le_mul (exp_le_exp.mpr (accum_le hg hg' s.property.2)) hu (accum_nonneg hj' _)
    (exp_pos _).le

theorem Galerkin.disk_bound (hx : Galerkin ht ρ D M ν A χ n p w X)
    (h : Tracks ht M D ν A χ φ p w Y P Q) (hd : Dual ρ C) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 < χ) (s : Window T) :
    ‖(X-diskPath n Y) s‖^2 ≤ exp (diskBudget ht H C D M ν A χ n Y) *
      (2*residualCost C ν χ * diskDefect ht D M n Y Q) := by
  refine hx.disk_stability ?_ h.ready.cube h.ready.real (fun _ hi => hx.disk_change h hn hi)
    hd hn hν hc s
  rw [hx.start]
  change _ = diskPhase n (Y _)
  rw [h.init]

end Kawasaki.Energy

