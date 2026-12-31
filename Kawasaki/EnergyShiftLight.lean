import Kawasaki.EnergyBoundedTriple
import Kawasaki.EnergyEnhancedEquation
import Kawasaki.EnergyModeRemainder

/-! Testing the shifted equation against a finite Fourier multiplier of the remainder. -/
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

def shiftRate (ht : 0 ≤ T) (M ν A χ : ℝ) (W : Fin 3 → Paths H T)
    (X Z : Trajectory T) (i : RealMode) (t : ℝ) :=
  linearPart ν A i (unfoldPath ht X t) + A*rate i*amplitudes (unfoldPath ht Z t) i -
    χ*rate i*shiftedDrift ht M W i X t

def shiftWork (ht : 0 ≤ T) (A χ M : ℝ) (W : Fin 3 → Paths H T)
    (m : ℕ) (X Z : Trajectory T) (t : ℝ) :=
  2*A*(∑ i ∈ cut (2*m), component ρ m (unfoldPath ht X t) i *
    amplitudes (unfoldPath ht Z t) i) -
  2*χ*(∑ i ∈ cut (2*m), component ρ m (unfoldPath ht X t) i * shiftedDrift ht M W i X t)

theorem EnhancedEquation.mode_rate (hx : EnhancedEquation ht M ν A χ p Z W X) (i : RealMode) :
    Changes T (fun t => amplitudes (unfoldPath ht X t) i)
      (shiftRate ht M ν A χ W X Z i) := by
  have hi := time_int ((linearPart_cont ν A i).comp (unfold_cont ht X)) T
  have hz := (time_int (((continuous_apply i).comp amplitudes_cont).comp
    (unfold_cont ht Z)) T).const_mul (A*rate i)
  have hc := (hx.drift i).const_mul (χ*rate i)
  refine ⟨(hi.add hz).sub hc,fun t hs => ?_⟩
  have h := hx.equation i ⟨t,hs⟩
  unfold forcing at h
  unfold shiftRate
  have hf := hi.add hz
  simp only [Pi.add_def,Function.comp_def] at hi hz hf
  rw [integral_sub (hf.mono_measure (time_le hs.2)) (hc.mono_measure (time_le hs.2)),
    integral_add (hi.mono_measure (time_le hs.2)) (hz.mono_measure (time_le hs.2)),
    integral_const_mul,integral_const_mul,unfold_at ht X hs,
    unfold_at ht X (left_mem_Icc.mpr ht)]
  linarith

theorem EnhancedEquation.light_rate (hx : EnhancedEquation ht M ν A χ p Z W X)
    (m : ℕ) (i : RealMode) :
    Changes T (fun t => filterMode ρ m i*((unfoldPath ht X t) i)^2)
      (fun t => 2*(component ρ m (unfoldPath ht X t) i/rate i)*
        shiftRate ht M ν A χ W X Z i t) := by
  have he := ((hx.mode_rate i).square ht (rate i)).scale (filterMode ρ m i)
  convert he using 1
  · funext t
    rw [amplitudes,mul_pow,sq_sqrt (rate_pos i).le,mul_div_cancel_left₀ _ (rate_pos i).ne']
  funext t
  rw [component,row,spectrum_read]; ring

theorem EnhancedEquation.light_balance (hx : EnhancedEquation ht M ν A χ p Z W X) (m : ℕ) :
    Changes T (fun t => light ρ m (unfoldPath ht X t))
      (fun t => linearWork ρ ν A m (unfoldPath ht X t)+shiftWork ht A χ M W m X Z t) := by
  have he := Changes.sum (cut (2*m)) (hx.light_rate m)
  convert he using 1
  funext t
  rw [linearWork,shiftWork,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shiftRate]
  have hi := rate_pos i
  field_simp
  ring

end Kawasaki.Energy

