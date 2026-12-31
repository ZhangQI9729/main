import Kawasaki.EnergySpaceCoefficients

/-! The untruncated critical spacetime L⁴ bound. -/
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

theorem function4_meas (ht : 0 ≤ T) (X : Trajectory T) (ρ : Plane → ℝ) :
    StronglyMeasurable (fun s => function4 ρ (unfoldPath ht X s)) :=
  StronglyMeasurable.limUnder (l := atTop)
    (f := fun J s => profile ρ J (unfoldPath ht X s))
    (fun J => ((profile_cont ρ J).comp (unfold_cont ht X)).stronglyMeasurable)

theorem Spends.l4 (h : Spends ht ρ ν χ X B) (H : Cutoff ρ) (hn : 0 < ν) (hc : 0 < χ) :
    let f := fun t => function4 ρ (unfoldPath ht X t)
    MemLp f 4 (timeLaw T) ∧
    (∀ᵐ t ∂timeLaw T, transform4 (f t) = spectrum 0 (unfoldPath ht X t)) ∧
    ∫ t, ‖f t‖^4 ∂timeLaw T ≤ B/(χ/2) := by
  intro f
  have hs := (h.h1 H hn hc.le).1
  have hm : StronglyMeasurable f := function4_meas _ _ _
  have hj (J) := (fourthAt_cont ρ J).comp (unfold_cont ht X)
  have hl : ∀ᵐ t ∂timeLaw T,
      Tendsto (fun J => fourthAt ρ J (unfoldPath ht X t)) atTop (𝓝 (‖f t‖^4)) := by
    filter_upwards [hs] with t hh
    exact ((hh.converges H).norm.pow 4).congr' ((eventually_gt_atTop 0).mono
      fun _ hJ => profile_norm H hJ _)
  obtain ⟨hi,hb⟩ := fatou_moment (fun J => (hj J).measurable) (fun _ _ => sq_nonneg _)
    (fun J => time_int (hj J) T) ((eventually_gt_atTop 0).mono fun _ hJ =>
      h.fourth_bound hn hc hJ) (hm.norm.measurable.pow_const 4) hl
  refine ⟨?_,hs.mono fun _ hh => hh.coefficients H,hb⟩
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by finiteness)]
  norm_cast

end Kawasaki.Energy

