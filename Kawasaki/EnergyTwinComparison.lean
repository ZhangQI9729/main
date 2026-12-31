import Kawasaki.EnergyTwinLimit

/-! Pathwise continuous dependence on the starting point, for a common enhancement. -/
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

theorem DifferenceBound.comparison (h : DifferenceBound ht ν K X Y) (hK : 0 ≤ K)
    (hn : 0 ≤ ν) (hx : FiniteEnergy ht ρ χ X) (hy : FiniteEnergy ht ρ χ Y)
    (hs : s ∈ Icc 0 T) :
    ‖unfoldPath ht (X-Y) s‖^2 + ν*gradTime ht (X-Y) s ≤
      exp (K*(s+(gradTime ht X s+gradTime ht Y s))) * ‖unfoldPath ht (X-Y) 0‖^2 := by
  let D := X-Y
  let g := fun t => K*(1+(gradFull (unfoldPath ht X t)+gradFull (unfoldPath ht Y t)))
  have hg : Integrable g (timeLaw T) :=
    ((integrable_const (1:ℝ)).add (hx.2.1.add hy.2.1)).const_mul K
  have hg' (u) : 0 ≤ g u := mul_nonneg hK (add_nonneg zero_le_one
    (add_nonneg (tsum_nonneg (modeCost_nn _)) (tsum_nonneg (modeCost_nn _))))
  have hi := hx.growth_int hy K
  let R := fun u => ‖unfoldPath ht D 0‖^2 + accum (twinGrowth ht K X Y) u
  have he : Changes T R (twinGrowth ht K X Y) := by
    simpa only [zero_add] using (Changes.const T (‖unfoldPath ht D 0‖^2)).add (Changes.primitive hi)
  have hl (u) (hu : u ∈ Icc 0 T) :
      ‖unfoldPath ht (X-Y) u‖^2 + ν*gradTime ht (X-Y) u ≤ R u := by
    have hb := h (left_mem_Icc.mpr ht) hu hu.1
    simp only [gradTime,accum_zero,mul_zero,add_zero] at hb
    unfold R D gradTime
    linarith only [hb]
  have hh := (he.restrict hs.2).gronwall hs.1 (hg.mono_measure (time_le hs.2)) hg'
    (integrable_const 0) (fun _ => le_rfl) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' := hl u (Icc_subset_Icc_right hs.2 (Ioc_subset_Icc_self hu))
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
        (mul_nonneg hn (gradTime_nn _ _ _))).trans hu') (hg' u))
  have ha : accum g s = K*(s+(gradTime ht X s+gradTime ht Y s)) := by
    have h₁ := hx.2.1.mono_measure (time_le hs.2)
    have h₂ := hy.2.1.mono_measure (time_le hs.2)
    unfold accum g
    rw [integral_const_mul]
    erw [integral_add (integrable_const 1) (h₁.add h₂)]
    rw [time_const hs.1,mul_one,integral_add' h₁ h₂]
    rfl
  rw [ha,show R 0 = ‖unfoldPath ht (X-Y) 0‖^2 by simp [R,D,accum_zero],
    show accum (fun _ => 0) s = 0 by simp [accum],add_zero] at hh
  exact (hl s hs).trans hh

end Kawasaki.Energy

