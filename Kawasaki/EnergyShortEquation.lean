import Kawasaki.EnergyShorten

/-! Restriction of the full enhanced equation, including the four drift terms, to any prefix. -/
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

theorem shorten_drift (ht : 0 ≤ T) (ht' : 0 ≤ t) (h : t ≤ T) (M : ℝ) (W : Fin 3 → Paths H T)
    (i : RealMode) (X : Trajectory T) :
    shiftedDrift ht' M (fun j => shorten h (W j)) i (shorten h X) =ᵐ[timeLaw t]
      shiftedDrift ht M W i X := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp only [shiftedDrift,ordinaryPath,mixedPath,roughMode,Comparison.extend,shorten,unfoldPath,
    ContinuousMap.comp_apply,include_point ht' h (Ioc_subset_Icc_self hs),ContinuousMap.zero_apply]

theorem EnhancedEquation.shorten_to (hx : EnhancedEquation ht M ν A χ p Z W X)
    (ht' : 0 ≤ t) (h : t ≤ T) :
    EnhancedEquation ht' M ν A χ p (shorten h Z)
      (fun j => shorten h (W j)) (shorten h X) := by
  refine ⟨hx.start,hx.energy.shorten_to ht' h,fun i =>
    ((hx.drift i).mono_measure (time_le h)).congr (shorten_drift ht ht' h M W i X).symm,?_⟩
  intro i r
  have he (Y : Trajectory T) : unfoldPath ht' (shorten h Y) =ᵐ[timeLaw r] unfoldPath ht Y :=
    (shorten_ae ht ht' h Y).filter_mono (ae_mono (time_le r.property.2))
  have hl : (fun s => linearPart ν A i (unfoldPath ht' (shorten h X) s)) =ᵐ[timeLaw r]
      (fun s => linearPart ν A i (unfoldPath ht X s)) :=
    (he X).mono fun s hs => congrArg (linearPart ν A i) hs
  have hf : (fun s => amplitudes (unfoldPath ht' (shorten h Z) s) i) =ᵐ[timeLaw r]
      (fun s => amplitudes (unfoldPath ht Z s) i) :=
    (he Z).mono fun s hs => congrArg (fun x => amplitudes x i) hs
  rw [forcing,integral_congr_ae hl,integral_congr_ae hf,integral_congr_ae
    ((shorten_drift ht ht' h M W i X).filter_mono (ae_mono (time_le r.property.2)))]
  exact hx.equation i (includeTime h r)

theorem shorten_gradient (ht : 0 ≤ T) (ht' : 0 ≤ t) (h : t ≤ T) (X : Trajectory T) :
    gradTime ht' (shorten h X) t = gradTime ht X t :=
  integral_congr_ae ((shorten_ae ht ht' h X).mono fun _ hs => congrArg gradFull hs)

theorem shorten_fourth (ht : 0 ≤ T) (ht' : 0 ≤ t) (h : t ≤ T) (ρ : Plane → ℝ)
    (X : Trajectory T) :
    fourthTime ht' ρ (shorten h X) t = fourthTime ht ρ X t :=
  integral_congr_ae ((shorten_ae ht ht' h X).mono fun _ hs =>
    congrArg (fun z => ‖function4 ρ z‖^4) hs)

end Kawasaki.Energy

