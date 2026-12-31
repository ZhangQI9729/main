import Kawasaki.EnergyMildSolution

/-! From a martingale trajectory to the shifted energy equation and the local Wick cube. -/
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

structure Reduction (ht : 0 ≤ T) (M D ν A χ : ℝ) (φ : ℕ → ℕ) (p : Phase) (w : Noise T)
    (X Z : Trajectory T) (W : Fin 3 → Paths H T) (x f : ℝ → Rough H)
    (R : Fin 3 → C(Window T, Little H (-κ))) : Prop where
  observed : Tracks ht M D ν A χ φ p w X x f
  linear : LinearReference ht H M ν w Z
  triple : WickTriple D φ Z W
  smooth : SmoothTriple D φ (centeredPath Z) R
  regular : ∃ u, Regular T D φ x u f
  mild : ∃ y, FixedMass y T M ∧ (∀ t, unfoldPath ht Z t = loc (y t)) ∧
    MildRegularity ht ν A χ x y f
  enhanced : EnhancedEquation ht M ν A χ p Z W (X-Z)

theorem Tracks.reduction (h : Tracks ht M D ν A χ φ p w X x f)
    (hn : 0 < ν) (hc : 0 < χ) (hφ : StrictMono φ) (hp : Regular T D φ x u f)
    (hz : LinearReference ht H M ν w Z) (hw : WickTriple D φ Z W)
    (hr : SmoothTriple D φ (centeredPath Z) R) :
    Reduction ht M D ν A χ φ p w X Z W x f R := by
  refine ⟨h,hz,hw,hr,⟨u,hp⟩,?_,h.enhanced hn hc hφ hz hw⟩
  obtain ⟨y,hy,hM,hv,he⟩ := hz
  have he' : SameIncrements ν A χ T x y f := fun i t ht =>
    (h.equation i ⟨t,ht⟩).trans (he i ⟨t,ht⟩).symm
  exact ⟨y,hM,hv,he'.regularity h.ready (Ready.linear hy hM) hn ht⟩

theorem Reduction.local_cube (h : Reduction ht M D ν A χ φ p w X Z W x f R)
    (hφ : StrictMono φ) (hs : 0 < s) (hk : 0 < κ) (hk' : κ < 1/2) :
    ∃ V : C(Icc s T,Little H (1/2)),
      (∀ t : Icc s T, coeff H (1/2) (V t) = data (x t) - centeredPath Z (embedTime hs T t)) ∧
      (Tendsto (fun n => pathPower H (-κ) D 3 false (φ n)
        (modePath H (1/2) V + (centeredPath Z).comp (embedTime hs T))) atTop
        (𝓝 (pathTranslate H (mixed_rule hk hk').choose_spec 3 V
          (fun i => (extendTriple H κ D R i).comp (embedTime hs T))))) ∧
      ∀ᵐ t ∂timeLaw T, ∀ ht : t ∈ Icc s T, data (f t) =
        coeff H (-κ) (pathTranslate H (mixed_rule hk hk').choose_spec 3 V
          (fun i => (extendTriple H κ D R i).comp (embedTime hs T)) ⟨t,ht⟩) := by
  obtain ⟨y,hy,hz,he⟩ := h.mild
  obtain ⟨u,hp⟩ := h.regular
  obtain ⟨V,hv⟩ := he.shift hy hz hs
  have hx := h.observed.ready.mass
  have hr (t) : RealSpectrum (centeredPath Z t) := spectrum_real _ _
  have hv' (t) : RealSpectrum (coeff H (1/2) (V t)) := by
    rw [hv]
    exact real_sub (hx _ (embedTime hs T t).property).2 (hr _)
  exact ⟨V,hv,h.smooth.translate hφ hs hk hk' V hv' hr 3 le_rfl,
    identify_cube hs hk hk' h.smooth hφ hv hx hr hp⟩

end Kawasaki.Energy

