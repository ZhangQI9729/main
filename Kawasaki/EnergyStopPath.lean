import Kawasaki.EnergyExitPast

/-! Stopping the derivative before the first hit, with the zero extension off the Wiener support. -/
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


open Classical in
def stoppedSignal (ht : 0 ≤ T) (H : Cutoff ρ) (D ν r₀ : ℝ) (n : ℕ) (z : Phase)
    (J : Noise T → Trajectory T) (w : Noise T) (t : ℝ) : Phase :=
  if zeroStart ht w ∧ beforeExit r₀ (enhancedHeat ht H D ν n z w) (DPath.point ht t)
    then unfoldPath ht (J w) t else 0

theorem stoppedSignal_eval (ht : 0 ≤ T) (H : Cutoff ρ) (D ν r₀ : ℝ) (n : ℕ) (z : Phase)
    (J : Noise T → Trajectory T) (hw : zeroStart ht w) (s : Window T) :
    stoppedSignal ht H D ν r₀ n z J w s =
      {t : ℝ | t < exitTime r₀ (enhancedHeat ht H D ν n z w)}.indicator
        (unfoldPath ht (J w)) s := by
  classical
  have he : DPath.point ht s = s := Subtype.ext (clipTime_eq s.property)
  simp only [stoppedSignal,he,hw,true_and,beforeExit_iff,indicator,mem_setOf_eq]

theorem stoppedSignal_meas (ht : 0 ≤ T) (H : Cutoff ρ) (D ν r₀ : ℝ) (n : ℕ)
    (z : Phase) (hj : Measurable J) :
    Measurable (Function.uncurry (stoppedSignal ht H D ν r₀ n z J)) := by
  classical
  have hv : Measurable (fun p : Noise T × ℝ => unfoldPath ht (J p.1) p.2) :=
    (show Continuous (fun p : Trajectory T × ℝ => unfoldPath ht p.1 p.2)
      from continuous_fst.eval ((DPath.point_cont ht).comp continuous_snd)).measurable.comp
        ((hj.comp measurable_fst).prodMk measurable_snd)
  have he : MeasurableSet {p : Noise T × ℝ | zeroStart ht p.1 ∧
      beforeExit r₀ (enhancedHeat ht H D ν n z p.1) (DPath.point ht p.2)} :=
    (measurable_fst (zeroStart_meas ht)).inter (exit_event ht H D ν r₀ n z)
  exact Measurable.ite he hv measurable_const

theorem stoppedSignal_past (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (D r₀ : ℝ) (z : Phase) (hQ : Wiener T σ Q)
    (hj : ∀ l : Window T, Past Q l (fun w => J w l)) (l : Window T) :
    Past Q l (fun w => stoppedSignal ht H D ν r₀ n z J w l) := by
  intro u t hu ht' y hy
  filter_upwards [hj l u t hu ht' y hy,hQ.zero ht] with w hw hw'
  have hs := (same_pulse y ht' w).earlier hu
  have hp := beforeExit_causal ht H hn hν D r₀ z hw' hs
  have hm : zeroStart ht (w + pulse T u t y) := (zeroStart_same ht hs).mp hw'
  rw [stoppedSignal_eval _ _ _ _ _ _ _ _ hm,stoppedSignal_eval _ _ _ _ _ _ _ _ hw']
  have he := (beforeExit_iff _ _ _).symm.trans (hp.trans (beforeExit_iff _ _ _))
  simp only [indicator,mem_setOf_eq,unfold_eq,hw]
  exact if_congr he.symm rfl rfl

end Kawasaki.Energy

