import Kawasaki.EnergyTwinComparison

/-! Differential and integrated two-solution estimates, and pathwise uniqueness for the shifted equation. -/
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

theorem enhanced_difference (H : Cutoff ρ) (hn : 0 < ν) (hc : 0 < χ) (M A U : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ} {ht : 0 ≤ T} {D : ℝ} {φ : ℕ → ℕ} {p q : Phase}
      {X Y Z : Trajectory T} {W : Fin 3 → Paths H T},
      WickTriple D φ Z W → Tendsto φ atTop atTop → ‖W‖ ≤ U →
      EnhancedEquation ht M ν A χ p Z W X → EnhancedEquation ht M ν A χ q Z W Y →
      DifferenceBound ht ν K X Y ∧
      (∀ᵐ t ∂timeLaw T, DifferentiableAt ℝ (fun s => ‖unfoldPath ht (X-Y) s‖^2) t ∧
        deriv (fun s => ‖unfoldPath ht (X-Y) s‖^2) t + ν*gradFull (unfoldPath ht (X-Y) t) ≤
        K*(1+‖function4 ρ (unfoldPath ht X t)‖^4+‖function4 ρ (unfoldPath ht Y t)‖^4+
          gradFull (unfoldPath ht X t)+gradFull (unfoldPath ht Y t))*‖unfoldPath ht (X-Y) t‖^2) ∧
      (∀ s : Window T, ‖X s - Y s‖^2 + ν*gradTime ht (X-Y) s ≤
        exp (K*(s.val+(gradTime ht X s+gradTime ht Y s))) * ‖p-q‖^2) := by
  obtain ⟨C,hd⟩ := dual_exists H
  have hk := differenceFactor_pos hn C A χ (cap M U)
  refine ⟨_,hk,?_⟩
  intro T ht D φ p q X Y Z W hw hφ hU hx hy
  have he := hx.difference_bound hy hd hn hc hw hφ hU
  refine ⟨he,?_,?_⟩
  · filter_upwards [he.ae hx.energy hy.energy H hc.le] with t hh
    refine ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hk.le)
      (sq_nonneg _))⟩
    linarith only [pow_nonneg (norm_nonneg (function4 ρ (unfoldPath ht X t))) 4,
      pow_nonneg (norm_nonneg (function4 ρ (unfoldPath ht Y t))) 4]
  intro s
  have hh := he.comparison hk.le hn.le hx.energy hy.energy s.property
  rw [unfold_eq,unfold_at ht (X-Y) (left_mem_Icc.mpr ht),ContinuousMap.sub_apply,
    ContinuousMap.sub_apply,hx.start,hy.start,sub_sub_sub_cancel_right] at hh
  exact hh

theorem EnhancedEquation.unique (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hy : EnhancedEquation ht M ν A χ p Z W Y) (hn : 0 < ν) (hc : 0 < χ)
    (hw : WickTriple D φ Z W) (hφ : Tendsto φ atTop atTop) : X = Y := by
  obtain ⟨_,_,hk⟩ := enhanced_difference H hn hc M A ‖W‖
  refine ContinuousMap.ext fun s => sub_eq_zero.mp (norm_eq_zero.mp ?_)
  have hh := (hk hw hφ le_rfl hx hy).2.2 s
  rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hh
  nlinarith [mul_nonneg hn.le (gradTime_nn ht (X-Y) s)]

end Kawasaki.Energy

