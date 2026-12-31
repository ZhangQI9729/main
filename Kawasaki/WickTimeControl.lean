import Kawasaki.TimeGridIncrements
import Kawasaki.GaussianWick

/-! Reduction of path moments to estimates for the finite trigonometric polynomials. No time independence is used. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}

def pathCutoffs (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (Z : Ω → C(Window T,Spectrum))
    (b : Bool) (J : ℕ) (x : Ω) :=
  pathPower H (-s) D m b J (Z x)

variable {e : Bool} {y : ℕ → ℝ}

def pathPowerAt {I : Type*} [TopologicalSpace I] (H : Cutoff ρ) (s D : ℝ)
    (m : ℕ) (b : Bool) (R : ℝ) (z : C(I,Spectrum)) : C(I,Little H s) :=
  ContinuousMap.comp ⟨_,Chaos.powerAt_cont H s D m b R⟩ z

theorem pathPowerAt_cont {I : Type*} [TopologicalSpace I] (H : Cutoff ρ) (s D : ℝ)
    (m : ℕ) (b : Bool) (R : ℝ) : Continuous (pathPowerAt (I := I) H s D m b R) :=
  ContinuousMap.continuous_postcomp ⟨_,Chaos.powerAt_cont H s D m b R⟩

theorem pathPowerAt_nat {I : Type*} [TopologicalSpace I] (H : Cutoff ρ) (s D : ℝ)
    (m : ℕ) (b : Bool) (n : ℕ) (z : C(I,Spectrum)) :
    pathPowerAt H s D m b n z = pathPower H s D m b n z := by
  ext1 t
  exact congrFun (Chaos.powerAt_nat H s D m b n) (z t)

def pathPair (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (Z : Ω → C(Window T,Spectrum))
    (e : Bool) (y : ℕ → ℝ) (b : Bool) (i : ℕ) (x : Ω) : C(Window T,Little H (-s)) :=
  ContinuousMap.comp ⟨_,Chaos.radiusPair_cont H (-s) D m e y b i⟩ (Z x)

def CutoffIncrements (P : Measure Ω) (H : Cutoff ρ) (s D : ℝ) (m : ℕ)
    (Z : Ω → C(Window T,Spectrum)) (L : ℕ) (e : Bool) (y : ℕ → ℝ) :=
  ∀ p : ℕ, 3 ≤ p → ∃ B ≥ (0:ℝ), ∀ n : ℕ, ∀ b i, i ≤ 2^(n+1) →
    TimeGrid.Increments P (pathPair H s D m Z e y b i) p (B*((2:ℝ)^n)^(L*p))

def Marginals (P : Measure Ω) (Z : Ω → C(Window T,Spectrum)) (M D : ℝ) :=
  ∀ t, MeasurePreserving (fun x => Z x t) P (reference M D)

variable (hZ : StronglyMeasurable Z) (hz : Marginals P Z M D)
    (ht : CutoffIncrements P H s D m Z L e y)

include hZ in
theorem pathCutoffs_meas (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (J : ℕ) :
    StronglyMeasurable (pathCutoffs H s D m Z b J) :=
  (pathPower_cont H _ _ _ _ _).comp_stronglyMeasurable hZ

include hZ in
theorem pathPair_meas (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (e : Bool) (y : ℕ → ℝ)
    (b : Bool) (J : ℕ) : StronglyMeasurable (pathPair H s D m Z e y b J) :=
  (ContinuousMap.continuous_postcomp ⟨_,Chaos.radiusPair_cont H (-s) D m e y b J⟩).comp_stronglyMeasurable hZ

include hz in
omit [IsProbabilityMeasure P] in
theorem Marginals.pair_lp (H : Cutoff ρ) (s : ℝ) (m : ℕ) (e : Bool) (y : ℕ → ℝ) (b : Bool) (J : ℕ) (t : Window T) :
    AllLp P (fun x => pathPair H s D m Z e y b J x t) :=
  fun p hp => (Chaos.radiusPair_lp H (-s) M D m e y b J p hp).comp_measurePreserving (hz t)

include hz hZ ht in
theorem CutoffIncrements.all (hT : 0 < T) (b : Bool) (i : ℕ) :
    AllLp P (pathPair H s D m Z e y b i) := by
  apply TimeGrid.path_all hT (pathPair_meas hZ _ _ _ _ e y _ _).aestronglyMeasurable (hz.pair_lp _ _ _ e y _ _)
  · intro p
    refine ⟨∫ z, ‖Chaos.radiusPair H (-s) D m e y b i z‖^(2*p) ∂reference M D,
      integral_nonneg (fun _ => by positivity),fun t => ?_⟩
    rw [← (hz t).map_eq,integral_map (hz t).measurable.aemeasurable
      (((Chaos.radiusPair_cont _ _ _ _ _ _ _ _).norm.pow _).aestronglyMeasurable)]
    exact le_rfl
  intro p hp
  obtain ⟨B,hB,h⟩ := ht p hp
  exact ⟨_,mul_nonneg hB (by positivity),h i b i ((Nat.lt_two_pow_self (n := i+1)).le.trans'
    (Nat.le_succ _))⟩

end Kawasaki.Wick

