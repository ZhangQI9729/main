import Kawasaki.EnergyControlledGrowth

/-! Causality on every prefix, transferred to the directional derivative by uniqueness of limits. -/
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


theorem Galerkin.shorten_to (hx : Galerkin ht ρ D M ν A χ n p w X) (l : Window T) :
    Galerkin l.property.1 ρ D M ν A χ n p (fun i => shorten l.property.2 (w i))
      (shorten l.property.2 X) := by
  refine ⟨fun _ => hx.band _,hx.start,fun i hi r => ?_⟩
  have he : unfoldPath l.property.1 (shorten l.property.2 X) =ᵐ[timeLaw r] unfoldPath ht X :=
    (shorten_ae ht l.property.1 l.property.2 X).filter_mono (ae_mono (time_le r.property.2))
  have hl := he.mono fun _ he => congrArg (linearPart ν A i) he
  have hs := he.mono fun _ he => congrArg (sharpCube ρ D M n i) he
  rw [weakNoise,integral_congr_ae hl,integral_congr_ae hs]
  simpa only [weakNoise,zero_mul,add_zero] using hx.equation i hi (includeTime l.property.2 r)

theorem Galerkin.causal (hx : Galerkin ht ρ D M ν A χ n p w X)
    (hy : Galerkin ht ρ D M ν A χ n p v Y) (H : Cutoff ρ) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 < χ) (hs : SameBefore l w v) :
    X l = Y l := by
  have he : (fun i => shorten l.property.2 (w i)) = (fun i => shorten l.property.2 (v i)) :=
    funext fun i => ContinuousMap.ext fun s => hs i (includeTime l.property.2 s) s.property.2
  have ha := (hx.shorten_to l).run_eq H hn hν hc
  rw [he,(hy.shorten_to l).run_eq H hn hν hc] at ha
  exact congrArg (fun Z : Trajectory l => Z ⟨l,l.property.1,le_rfl⟩) ha.symm

theorem initialDerivative_causal (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (p q : Phase)
    (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) (hs : SameBefore l w v) :
    initialDerivative ht H hn D M ν A χ p q w l = initialDerivative ht H hn D M ν A χ p q v l := by
  have hv (i) : v i ⟨0,le_rfl,ht⟩ = 0 :=
    (hs i ⟨0,le_rfl,ht⟩ l.property.1).symm.trans (hw i)
  have ha := (ContinuousMap.evalCLM ℝ l).hasFDerivAt.comp_hasDerivAt 0
    (diskRun_initial ht H hn hν hc D M A p q hw)
  have hb := (ContinuousMap.evalCLM ℝ l).hasFDerivAt.comp_hasDerivAt 0
    (diskRun_initial ht H hn hν hc D M A p q hv)
  have he (u : ℝ) := (diskRun_solves ht H hn hν hc D M A (p + u • q) hw).causal
    (diskRun_solves ht H hn hν hc D M A _ hv) H hn hν hc hs
  simp only [Function.comp_def,ContinuousMap.evalCLM_apply,he] at ha hb
  exact ha.unique hb

end Kawasaki.Energy

