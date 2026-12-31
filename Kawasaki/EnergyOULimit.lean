import Kawasaki.EnergyOUComparison

/-! Weak convergence on H⁻¹ and hence on every finite collection of real modes. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A M T D C K L t : ℝ}
  {ht : 0 ≤ T} {X Y : Trajectory T} {p q : Phase} {i : RealMode} {n : ℕ}
  {w v : Noise T} {φ : ℕ → ℕ}
  {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m} {B : RealMode → ℝ → W → ℝ} {σ : ℝ} {G : ℝ → ℝ}
open scoped BoundedContinuousFunction
variable {f : Phase →ᵇ ℝ} {c : ℝ≥0} {F : Family H M D ν A 0 σ} {μ : ProbabilityMeasure Phase}

def Family.probAt (F : Family H M D ν A 0 σ) (p : Phase) (t : ℝ≥0) : ProbabilityMeasure Phase :=
  ⟨F.kernel t p,inferInstance⟩

theorem Family.ou_limit (F : Family H M D ν A 0 σ) (hA : A < 4*π^2*ν)
    (hi : F.Invariant μ.toMeasure) (p : Phase) :
    Tendsto (F.probAt p) atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨K,hK⟩ ⟨c,hc⟩
  let g : Phase →ᵇ ℝ := ⟨⟨f,hc.continuous⟩,K,hK⟩
  exact F.ou_integral hA hi (f := g) hc hK p

theorem Family.ou_finite (F : Family H M D ν A 0 σ) (hA : A < 4*π^2*ν)
    (hi : F.Invariant μ.toMeasure) (p : Phase) (S : Finset RealMode) :
    let g := S.restrict ∘ amplitudes
    let hm : Continuous g := (continuous_pi (fun i => continuous_apply i.val)).comp amplitudes_cont
    Tendsto (fun t => (F.probAt p t).map hm.measurable.aemeasurable) atTop
      (𝓝 (μ.map hm.measurable.aemeasurable)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (F.ou_limit hA hi p)
    ((continuous_pi (fun i => continuous_apply i.val)).comp amplitudes_cont)

end Kawasaki.Energy

