import Kawasaki.EnergyShiftCost

/-! Finite energy inequality at two independent frequency cutoffs. -/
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

theorem EnhancedEquation.low_energy (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hd : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ) (hm : 0 < m) (h : 2*m ≤ n)
    (hz : ∀ s, NoiseBound ρ D M B n (Z s)) (hs : s ∈ Icc 0 T) :
    light ρ m (unfoldPath ht X s) + accum (dissipation ht ρ ν χ m n X) s ≤
      exp (T*loadRate C ν A χ B) * (light ρ m (unfoldPath ht X 0) +
        accum (shiftCost ht (loadRate C ν A χ B) (loadConst C ν A χ B) ν χ D M W m n X Z) T) := by
  have hk := loadRate_nn hn C A χ B
  have hl := loadConst_nn hn C A χ B
  refine (hx.light_balance m).coercive hs hk (dis_int ht ρ ν χ m n X)
    (dis_nn ht ρ hn.le hc m n X) (hx.cost_int _ _ D m n)
    (shiftCost_nn ht hk hl hn hc D M W hm h X Z) (light_nn H _ _) ?_
  refine ae_of_all _ fun t => ?_
  have hz' : NoiseBound ρ D M B n (unfoldPath ht Z t) := hz (DPath.point ht t)
  have hu := hd.projectedWork_le H hn hc hm h hz' A (unfoldPath ht X t)
  have hv := shiftWork_le ht D M A hc W m n X Z t
  have hw := mul_le_mul_of_nonneg_left (mass_bound H ht X hm t) hk
  unfold dissipation shiftCost dissipDiff
  linarith only [hu,hv,hw]

theorem EnhancedEquation.cost_limit (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hn : 0 < ν) (hc : 0 < χ) (K L : ℝ) (hφ : Tendsto φ atTop atTop)
    (hψ : Tendsto ψ atTop atTop)
    (hw : Tendsto (fun j => accum (shiftGap ht D M χ W (φ j) (ψ j) X Z X) T) atTop (𝓝 0)) :
    Tendsto (fun j => accum (shiftCost ht K L ν χ D M W (φ j) (ψ j) X Z) T)
      atTop (𝓝 (T*L)) := by
  obtain ⟨_,he⟩ := hx.energy.spends H hn hc.le
  have ha := ((((massTail_limit X).comp hφ).const_mul K).const_add L).const_mul T
  have hb := he.dissip_limit H hn hc.le hφ hψ
  have hd := (he.fourthGap_zero H hn hc hφ hψ).const_mul χ
  have h := ((ha.add hb).add hd).add hw
  simp only [mul_zero,add_zero] at h
  exact h.congr fun j => (hx.cost_eq K L D (φ j) (ψ j)).symm

end Kawasaki.Energy

