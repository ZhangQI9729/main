import Kawasaki.EnergyOULimit

/-! The stable case from the model coefficients alone, with the full Gaussian transition law and its weak limit. -/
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

theorem stable_ou (H : Cutoff ρ) (M : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hn : 0 < ν) (hA : A < 4*π^2*ν) :
    let Φ := OU.gaussianField M a d ν A
    let μ := Φ.map state_meas.aemeasurable
    Summable (fun i => OU.equilibriumVar a d ν A i / (1+rate i)) ∧
    μ.toMeasure.map amplitudes = OU.modeLaw a d ν A ∧
    ∃ F : Family H M (wickScale a d ν) ν A 0 (1/(a*d^2)),
      F.Invariant μ.toMeasure ∧
      (∀ t : ℝ≥0, ∀ p, (F.kernel t p).map amplitudes =
        (ouProduct a d ν A t).map (ouShift ν A t p)) ∧
      (∀ p, Tendsto (F.probAt p) atTop (𝓝 μ)) ∧
      ∀ t : ℝ≥0, 0 < t → UniqueFinite (F.kernel t) μ.toMeasure := by
  intro Φ μ
  obtain ⟨_,_,Φ₀,W,m,Q,hQ,Y,U,V,F,_,hi,hs,hr,_⟩ := fixed_mean H M A ha hd hn (Or.inr ⟨rfl,hA⟩)
  have he : Q.map Y.initial = Φ.toMeasure :=
    OU.stationary_marginal H M ha hd hn hA hs
  have hm : μ.toMeasure = Q.map (position Y 0) := (position_law he).symm
  have hv : μ.toMeasure = Φ₀.toMeasure.map state := hm.trans (position_law hi)
  have hμ : F.Invariant μ.toMeasure := hv.symm ▸ hr.invariant
  refine ⟨(stable_trace ha hd hn hA).2,?_,F,hμ,fun t p => (F.atTime t t.property).ou_law ha hd p,
    F.ou_limit hA hμ,fun t ht => hv.symm ▸ hr.unique t ht⟩
  rw [hm,Measure.map_map amplitudes_cont.measurable (position_meas _ _),← OU.real_law hs ha hd hn hA]
  apply congrArg (Measure.map · Q)
  funext w i
  have hf := congrFun (place_mode (by norm_num [roughOrder] : -1 < roughOrder) (trace Y w 0)) i
  change amplitudes (loc (trace Y w 0)) i = OU.modePath Y i w 0
  rw [OU.initial_eq]
  exact hf.trans (congrArg (fun u => read u i) (trace_coeff Y w le_rfl zero_lt_one))

end Kawasaki.Energy

