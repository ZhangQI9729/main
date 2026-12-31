import Kawasaki.EquilibriumConclusion

/-! Nonequilibrium convergence under e:init with sharp entropy and the initial density formula. -/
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

def InitialConclusion (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ)
    (ha : 0 < a) (b d : ℝ) (q π : ∀ n, ProbabilityMeasure (Config (Grid (size n))))
    (πD : ProbabilityMeasure TorusDist) (H : Cutoff ρ) (M ν A χ : ℝ)
    (Φ : ProbabilityMeasure Spectrum) :=
  ∃ (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W)
      (U V : WickMap H),
    StationarySolution Q Y M a d ν A χ U V ∧
    (0 < χ → Wick.CutoffLimits P Y M (wickScale a d ν) U V) ∧
    UniqueSolution Q Y.history Y M a d ν A χ (U ∘ Y.base) (V ∘ Y.base) ∧
    UniqueSolution P Y.history Y M a d ν A χ (U ∘ Y.base) (V ∘ Y.base) ∧
    UniqueProblem H Q Y.history Y.asDual M a d ν A χ ∧
    UniqueProblem H P Y.history Y.asDual M a d ν A χ ∧
    P.map (Y.asDual 0) = TorusDist.asClassical πD ∧
    Q.map (Y.asDual 0) = TorusDist.asClassical (TorusDist.recover Φ) ∧
    P.map Y.initialDist = πD ∧ Q.map Y.initialDist = TorusDist.recover Φ ∧
    (∀ᵐ x ∂πD.toMeasure, x.modes ∈ allNegative H) ∧
    klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure ≠ ∞ ∧
    MicroscopicLimit K β ha b d π P Y ∧ MicroscopicLimit K β ha b d q Q Y ∧ P ≪ Q ∧
    ∀ s : ℝ, ∀ hs : 0 < s, ∀ T, ∀ ht : 0 ≤ T,
      P.map (Y.path hs T) = (Q.map (Y.path hs T)).withDensity
        (πD.toMeasure.rnDeriv (TorusDist.recover Φ).toMeasure ∘ DPath.startDist H s ht) ∧
      klDiv (P.map (Y.path hs T)) (Q.map (Y.path hs T)) =
        klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure ∧
      klDiv (P.map (Y.path hs T)) (Q.map (Y.path hs T)) ≤
        liminf (fun n => klDiv (π n).toMeasure (q n).toMeasure) atTop

theorem Equilibrium.MainResult.prescribed_limit (h : Equilibrium.MainResult hx H d M ν A χ Φ)
    (hd : 0 < d) (hν : 0 < ν) (hc : 0 ≤ χ)
    (hi : InitialDistributions π K d b πD) (hb : Equilibrium.InitialBound hx π) :
    InitialConclusion K β ha b d (fun n => (hx n).initialLaw) π πD H M ν A χ Φ := by
  obtain ⟨η,hη,W,mW,P,Q,hP,hQ,Y,U,V,hπ,hq,hp,h0,hΦ,hu,hf,hl,hr,hac,he⟩ :=
    h.distribution_paths hi hb
  refine ⟨W,mW,P,Q,hP,hQ,Y,U,V,hq,
    fun hpos => Wick.stationary_transfer hq ha hd hν hpos hac,
    hq.toFieldSolution.martingaleSolution.unique ha hd hν,
    hp.unique ha hd hν,hq.toFieldSolution.martingaleSolution.classical_unique ha hd hν hc,
    hp.classical_unique ha hd hν hc,FieldVersions.dual_initial h0,FieldVersions.dual_initial hΦ,
    h0,hΦ,hu,hf,hl.arbitrary hπ,hr.arbitrary,hac,fun s hs T ht => ?_⟩
  have hw := h.window_entropy hν hd hp hq h0 hΦ hf hs ht
  exact ⟨hw.1,hw.2,(he s hs T ht).2⟩

end Kawasaki

