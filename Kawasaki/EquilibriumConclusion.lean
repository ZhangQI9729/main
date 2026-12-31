import Kawasaki.RealizedDynamics
import Kawasaki.UniqueProblem
import Kawasaki.WindowEntropy
import Kawasaki.StationaryTransfer

/-! Canonical equilibrium, including convergence on both Skorokhod path spaces. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ η : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {Φ π₀ : ProbabilityMeasure Spectrum}
    {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {πD : ProbabilityMeasure TorusDist}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W}
variable {q : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}

omit [IsProbabilityMeasure P] in
theorem FieldVersions.dual_initial {πD : ProbabilityMeasure TorusDist}
    (h : P.map Y.initialDist = πD.toMeasure) : P.map (Y.asDual 0) = TorusDist.asClassical πD := by
  change _ = πD.toMeasure.map TorusDist.classical
  rw [← h,Measure.map_map TorusDist.classical.continuous.measurable Y.initialDist_meas]
  exact congrArg (Measure.map · P) (funext fun w => by
    simp only [Function.comp_apply,← Y.dual_zero,TorusDist.classical.apply_symm_apply])

def EquilibriumConclusion (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ)
    (ha : 0 < a) (b d : ℝ) (q : ∀ n, ProbabilityMeasure (Config (Grid (size n))))
    (H : Cutoff ρ) (M ν A χ : ℝ) (Φ : ProbabilityMeasure Spectrum) :=
  ∃ (W : Type) (_ : MeasurableSpace W) (Q : Measure W) (_ : IsProbabilityMeasure Q)
      (Y : FieldVersions H W) (U V : WickMap H),
    StationarySolution Q Y M a d ν A χ U V ∧
    (0 < χ → Wick.CutoffLimits Q Y M (wickScale a d ν) U V) ∧
    UniqueSolution Q Y.history Y M a d ν A χ (U ∘ Y.base) (V ∘ Y.base) ∧
    UniqueProblem H Q Y.history Y.asDual M a d ν A χ ∧
    Q.map (Y.asDual 0) = TorusDist.asClassical (TorusDist.recover Φ) ∧
    Q.map Y.initial = Φ ∧ Q.map Y.initialDist = TorusDist.recover Φ ∧
    MicroscopicLimit K β ha b d q Q Y ∧
    ∀ s : ℝ, ∀ hs : 0 < s,
      WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (q n).toMeasure)
        (observedField H (-s) K d b) Q (Y.field hs 0)

theorem Equilibrium.MainResult.canonical_limit (h : Equilibrium.MainResult hx H d M ν A χ Φ)
    (hd : 0 < d) (hν : 0 < ν) (hc : 0 ≤ χ) :
    EquilibriumConclusion K β ha b d (fun n => (hx n).initialLaw) H M ν A χ Φ := by
  obtain ⟨W,mW,Q,hQ,Y,U,V,hq,hΦ,hl,he⟩ := h.equilibrium
  have hi : Q.map Y.initial = (TorusDist.law (TorusDist.recover Φ)).toMeasure := by
    rw [h.equilibrium_law,hΦ]
  exact ⟨W,mW,Q,hQ,Y,U,V,hq,
    fun hpos => Wick.stationary_transfer hq ha hd hν hpos Measure.AbsolutelyContinuous.rfl,
    hq.toFieldSolution.martingaleSolution.unique ha hd hν,
    hq.toFieldSolution.martingaleSolution.classical_unique ha hd hν hc,
    FieldVersions.dual_initial (FieldVersions.initial_distribution hi),hΦ,
    FieldVersions.initial_distribution hi,hl.arbitrary,fun s hs => (he s hs).1⟩

end Kawasaki

