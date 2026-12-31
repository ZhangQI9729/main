import Kawasaki.EnergyMildRegularity
import Kawasaki.EnergyEnhancedStarts
import Kawasaki.WickPathLimit

/-! On any positive time interval the original field minus the centered convolution has a continuous positive-regularity version. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}

variable {ht : 0 ≤ T} {w : Noise T} {X Y Z : Trajectory T} {p : Phase} {q : Frequency}
  {b : ℝ} {U F L : ℝ → ℝ}
variable {W : Fin 3 → Paths H T} {δ : ℝ} {ψ : ℕ → ℕ}
open Wick

def embedTime (hs : 0 < s) (T : ℝ) : C(Icc s T, Window T) :=
  ⟨fun t => ⟨t,hs.le.trans t.property.1,t.property.2⟩,continuous_subtype_val.subtype_mk _⟩

theorem phase_mean (H : Cutoff ρ) (M a : ℝ) : ∃ U : Little H a, coeff H a U = spectrum M 0 := by
  apply (little_iff_vanish H).mpr
  apply finite_vanish H a (S := {0})
  intro k hk
  have h : k ≠ 0 := by simpa using hk
  rw [spectrum,assemble_ne h]
  unfold assemble
  split
  · simp [pairValue,amplitudes]
  split <;> simp [pairValue,amplitudes]

theorem MildRegularity.shift (h : MildRegularity ht ν A χ x y f)
    (hy : FixedMass y T M) (hz : ∀ s, unfoldPath ht Z s = loc (y s)) (hs : 0 < s) :
    ∃ V : C(Icc s T,Little H (1/2)), ∀ t : Icc s T,
      coeff H (1/2) (V t) = data (x t) - centeredPath Z (embedTime hs T t) := by
  obtain ⟨U,hU⟩ := h.positive _ hs
  obtain ⟨V,hV⟩ := phase_mean H M (1/2)
  let L : C(Little H (5/4),Little H (1/2)) :=
    ⟨_,(lipschitz_weaken H (by norm_num : (1:ℝ)/2 < 5/4)).continuous⟩
  refine ⟨L.comp U + ContinuousMap.const _ V,fun t => ?_⟩
  let v := embedTime hs T t
  have he : data (y t) = spectrum M 0 + centeredPath Z v := by
    have hr : RealAt M (y t) := hy _ v.property
    change _ = spectrum M 0 + spectrum 0 (Z v)
    rw [← spectrum_split,zero_add,← unfold_eq ht Z v,hz]
    exact (loc_spec hr).symm
  have hc := coeff_sub H (1/2) (L (U t)+V) V
  rw [add_sub_cancel_right,hV,show coeff H (1/2) (L (U t)) = _ from
    coeff_weaken H (by norm_num : (1:ℝ)/2 < 5/4) (U t),hU,data_sub,he] at hc
  exact (eq_sub_iff_add_eq.mp hc).symm.trans (by change _ = data (x t)-centeredPath Z v; abel)

end Kawasaki.Energy

