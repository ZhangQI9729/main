import Kawasaki.EnergyBandMonotone
import Kawasaki.EnergyRectangle

/-! The difference of Galerkin equations for driving signals differing by an L² control. -/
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


def driveSpeed (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M ν A χ : ℝ) (n : ℕ) (X : Trajectory T)
    (i : RealMode) (t : ℝ) :=
  linearPart ν A i (unfoldPath ht X t) - χ*rate i*sharpCube ρ D M n i (unfoldPath ht X t)

theorem driveSpeed_int (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n)
    (D M ν A χ : ℝ) (X : Trajectory T) (i : RealMode) :
    Integrable (driveSpeed ht ρ D M ν A χ n X i) (timeLaw T) :=
  (time_int ((linearPart_cont ν A i).comp (unfold_cont ht X)) T).sub
    ((time_int ((sharpCube_cont H hn D M i).comp (unfold_cont ht X)) T).const_mul _)

theorem Galerkin.driven (hx : Galerkin ht ρ D M ν A χ n p v X)
    (H : Cutoff ρ) (hn : 0 < n) (hi : i ∈ cut n) (s : Window T) :
    amplitudes (X s) i = amplitudes (X ⟨0,le_rfl,ht⟩) i + v i s +
      ∫ t, driveSpeed ht ρ D M ν A χ n X i t ∂timeLaw s := by
  have he := hx.equation i hi s
  unfold weakNoise at he
  have ha := time_int ((linearPart_cont ν A i).comp (unfold_cont ht X)) s
  have hb := (time_int ((sharpCube_cont H hn D M i).comp (unfold_cont ht X)) s).const_mul (χ*rate i)
  simp only [Function.comp_def] at ha hb
  unfold driveSpeed
  rw [integral_sub ha hb,integral_const_mul]
  linear_combination he

theorem Galerkin.driven_diff (hx : Galerkin ht ρ D M ν A χ n p v X)
    (hy : Galerkin ht ρ D M ν A χ n q w Y)
    (H : Cutoff ρ) (hn : 0 < n) (hb : MemLp b 2 (timeLaw T)) (hw : Adds w v b)
    (hi : i ∈ cut n) :
    Changes T (fun t => amplitudes (unfoldPath ht (X-Y) t) i)
      (fun t => driveSpeed ht ρ D M ν A χ n X i t - driveSpeed ht ρ D M ν A χ n Y i t +
        amplitudes (b t) i) := by
  have ha := driveSpeed_int ht H hn D M ν A χ X i
  have hc' := driveSpeed_int ht H hn D M ν A χ Y i
  have hd := signal_int hb i
  refine ⟨(ha.sub hc').add hd,fun t hs => ?_⟩
  have hl := time_le hs.2
  have hg := (ha.sub hc').mono_measure hl
  simp only [Pi.sub_def] at hg
  change Integrable (fun r => amplitudes (b r) i) (timeLaw T) at hd
  rw [integral_add hg (hd.mono_measure hl),
    integral_sub (ha.mono_measure hl) (hc'.mono_measure hl)]
  simp_rw [unfold_sub,sub_amp]
  rw [unfold_at ht X hs,unfold_at ht Y hs,unfold_at ht X (left_mem_Icc.mpr ht),
    unfold_at ht Y (left_mem_Icc.mpr ht)]
  have hh := hw i ⟨t,hs⟩
  change v i _ - w i _ = ∫ t, amplitudes (b t) i ∂timeLaw t at hh
  linear_combination hx.driven H hn hi ⟨t,hs⟩ - hy.driven H hn hi ⟨t,hs⟩ + hh

end Kawasaki.Energy

