import Kawasaki.EnergyMildShift
import Kawasaki.ConvolutionTranslation

/-! The four powers needed for translation on any restricted time interval, including the constant term. -/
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
variable {κ : ℝ} {R : Fin 3 → C(Window T,Little H (-κ))} {ξ : C(Window T,Spectrum)}
open Convolution

def SmoothTriple (D : ℝ) (φ : ℕ → ℕ) (ξ : C(Window T,Spectrum))
    (R : Fin 3 → C(Window T,Little H (-κ))) :=
  ∀ j, Tendsto (fun n => pathPower H (-κ) D (j.val+1) false (φ n) ξ) atTop (𝓝 (R j))

theorem SmoothTriple.restrict (h : SmoothTriple D φ ξ R) (hs : 0 < s) (i : ℕ) (hi : i ≤ 3) :
    Tendsto (fun n => pathPower H (-κ) D i false (φ n) (ξ.comp (embedTime hs T))) atTop
      (𝓝 ((extendTriple H κ D R i).comp (embedTime hs T))) := by
  have hc (j : Fin 3) := ((ContinuousMap.continuous_precomp
    (Z := Little H (-κ)) (embedTime hs T)).tendsto _).comp (h j)
  interval_cases i
  · refine tendsto_const_nhds.congr fun n => ContinuousMap.ext fun t => ?_
    exact (constant_power H _ _ _ _).symm
  · exact hc 0
  · exact hc 1
  exact hc 2

theorem SmoothTriple.translate (h : SmoothTriple D φ ξ R)
    (hφ : StrictMono φ) (hs : 0 < s) (hk : 0 < κ) (hk' : κ < 1/2)
    (V : C(Icc s T,Little H (1/2)))
    (hv : ∀ t, RealSpectrum (coeff H (1/2) (V t)))
    (hz : ∀ t, RealSpectrum (ξ t)) (m : ℕ) (hm : m ≤ 3) :
    Tendsto (fun n => pathPower H (-κ) D m false (φ n)
      (modePath H (1/2) V + ξ.comp (embedTime hs T))) atTop
      (𝓝 (pathTranslate H (mixed_rule hk hk').choose_spec m V
        (fun i => (extendTriple H κ D R i).comp (embedTime hs T)))) :=
  translate_path_limit H _ (fun t => ⟨hv t,hz _⟩) hφ.tendsto_atTop
    (fun i hi => h.restrict hs i (hi.trans hm))

end Kawasaki.Energy

