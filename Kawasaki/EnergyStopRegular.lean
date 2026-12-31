import Kawasaki.EnergyStopPath

/-! The stopped derivative has at most one jump inside the time interval. -/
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


theorem stop_indicator_cont {f : ℝ → Phase} {k : ℝ → ℝ} {a : ℝ} {P : Prop}
    [Decidable P] (hf : Continuous f) (hk : Continuous k) (hs : k s ≠ a) :
    ContinuousAt (fun t => if P ∧ k t < a then f t else 0) s := by
  by_cases h : P
  · rcases hs.lt_or_gt with hlt|hgt
    · apply hf.continuousAt.congr
      filter_upwards [(hk.tendsto s).eventually_lt_const hlt] with t ht
      exact (if_pos ⟨h,ht⟩).symm
    apply (continuousAt_const (y := (0:Phase))).congr
    filter_upwards [(hk.tendsto s).eventually_const_lt hgt] with t ht
    exact (if_neg (fun e => ht.not_ge e.2.le)).symm
  simpa [h] using continuousAt_const (x := s) (y := (0:Phase))

theorem stoppedSignal_left (ht : 0 ≤ T) (H : Cutoff ρ) (D ν r₀ : ℝ) (n : ℕ) (z : Phase)
    (J : Noise T → Trajectory T) (w : Noise T) :
    ∀ᵐ t ∂timeLaw T, ContinuousWithinAt (stoppedSignal ht H D ν r₀ n z J w) (Iic t) t := by
  classical
  let W := enhancedHeat ht H D ν n z w
  let a := exitTime r₀ W
  have he : stoppedSignal ht H D ν r₀ n z J w =
      fun t => if zeroStart ht w ∧ (DPath.point ht t).val < a then unfoldPath ht (J w) t else 0 := by
    funext t
    unfold stoppedSignal
    exact if_congr (and_congr_right fun _ => beforeExit_iff _ _ _) rfl rfl
  rw [he]
  have hn : ∀ᵐ t ∂timeLaw T, t ≠ a := ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [hn,ae_restrict_mem measurableSet_Ioc] with t hh ht'
  have hm : (DPath.point ht t).val ≠ a := by
    change clipTime T t ≠ a
    rwa [clipTime_eq (Ioc_subset_Icc_self ht')]
  exact (stop_indicator_cont (P := zeroStart ht w) (unfold_cont ht (J w))
    (continuous_subtype_val.comp (DPath.point_cont ht)) hm).continuousWithinAt

theorem stoppedSignal_active (hw : zeroStart ht w)
    (hr : 0 < r₀) (hu : ‖enhancedHeat ht H D ν n z w‖ ≤ 2*r₀) (J : Noise T → Trajectory T) :
    stoppedSignal ht H D ν r₀ n z J w = unfoldPath ht (J w) := by
  funext t
  exact if_pos ⟨hw,sharp_no_exit hr hu _⟩

end Kawasaki.Energy

