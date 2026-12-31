import Kawasaki.EnergyGalerkinCausal
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The initial derivative is a Borel trajectory and is determined at each time by the past noise. -/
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


theorem Wiener.zero (hQ : Wiener T σ Q) (ht : 0 ≤ T) :
    ∀ᵐ w ∂Q, ∀ i, w i ⟨0,le_rfl,ht⟩ = 0 := by
  obtain ⟨_,_,_,_,_,_,_,h,rfl⟩ := hQ
  refine (ae_map_iff (noisePath_meas ht h).aemeasurable ?_).mpr ?_
  · rw [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((continuous_eval_const _).measurable.comp (measurable_pi_apply i)) measurable_const
  filter_upwards [noisePath_eval ht h] with w hw i
  rw [hw]
  exact congrFun (h.diag i).left.zero w

theorem diskRun_fixed_meas (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (p : Phase) :
    Measurable (diskRun ht ρ D M ν A χ n p) :=
  (diskRun_meas ht H D M A hn hν hc).comp (measurable_const.prodMk measurable_id)

theorem residual_continuous (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) :
    Continuous (residual ht hF) := by
  have hs : Continuous (fun X : Trajectory T => (⟨F,hF.continuous⟩ : C(Phase,Phase)).comp X) :=
    ContinuousMap.continuous_postcomp _
  exact continuous_id.sub ((timePrimitive ht).continuous.comp hs)

theorem parameter_deriv_meas {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ → E)
    (hf : Continuous f.uncurry) : Measurable (fun X => deriv (f X) 0) := by
  have he : Measurable (fun x : E => (x,(0:ℝ))) := measurable_id.prodMk measurable_const
  exact (measurable_deriv_with_param hf).comp he

theorem firstVariation_meas (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F)
    (hf : Continuous (response ht hF)) (p : Phase) :
    Measurable (fun X : Trajectory T => firstVariation ht hF X p) := by
  let V := ContinuousMap.const (Window T) p
  let f := fun (X : Trajectory T) (t : ℝ) => response ht hF (residual ht hF X + t • V)
  have hr := residual_continuous ht hF
  have ha : Continuous (fun u : Trajectory T × ℝ => residual ht hF u.1 + u.2 • V) :=
    (hr.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have h : Continuous (Function.uncurry f) := hf.comp ha
  have he : (fun X : Trajectory T => firstVariation ht hF X p) = fun X => deriv (f X) 0 :=
    funext fun X => (response_direction ht hF X V).deriv.symm
  rw [he]
  exact parameter_deriv_meas f h

theorem initialDerivative_meas (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (p q : Phase) :
    Measurable (initialDerivative ht H hn D M ν A χ p q) := by
  have he := firstVariation_meas ht (drift_smooth H hn D M ν A χ)
    (response_smooth ht H hn hν hc D M A).continuous (diskPhase n q)
  exact he.comp (diskRun_fixed_meas ht H hn hν hc D M A p)

theorem initialDerivative_past (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (p q : Phase) (hQ : Wiener T σ Q) (s : Window T) :
    Past Q s (fun w => initialDerivative ht H hn D M ν A χ p q w s) := by
  intro u t hu ht' y _
  filter_upwards [hQ.zero ht] with w hw
  exact (initialDerivative_causal ht H hn hν hc D M A p q hw ((same_pulse y ht' w).earlier hu)).symm

end Kawasaki.Energy

