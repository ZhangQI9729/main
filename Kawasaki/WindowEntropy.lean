import Kawasaki.UniqueSolution
import Kawasaki.DistributionRecovery

/-! The limiting path entropy is exactly the entropy of the initial law on distributions. -/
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
variable {Q : Measure W} [IsProbabilityMeasure Q] {qD : ProbabilityMeasure TorusDist}
    {U V : WickMap H}

omit [IsProbabilityMeasure P] in
theorem FieldVersions.tilt_entropy {s T : ℝ} (hs : 0 < s) (ht : 0 ≤ T)
    (hq : Q.map Y.initialDist = qD.toMeasure)
    (hac : πD.toMeasure ≪ qD.toMeasure)
    (he : P.map (Y.path hs T) = (Q.map (Y.path hs T)).withDensity
        (πD.toMeasure.rnDeriv qD.toMeasure ∘ DPath.startDist H s ht)) :
    klDiv (P.map (Y.path hs T)) (Q.map (Y.path hs T)) = klDiv πD.toMeasure qD.toMeasure := by
  have hm := DPath.startDist_meas H hs ht
  haveI := Measure.isProbabilityMeasure_map (μ := Q) (Y.path_meas hs ht).aemeasurable
  have hz : (Q.map (Y.path hs T)).map (DPath.startDist H s ht) = qD.toMeasure := by
    rw [Measure.map_map hm (Y.path_meas hs ht),Y.start_dist hs ht,hq]
  obtain ⟨R,_,hr⟩ := initial_change (π := πD) (μ := Q.map (Y.path hs T)) hm
    (hz.symm ▸ hac)
  have hd := hr.density
  rw [hz,← he] at hd
  rw [← hd,hr.entropy,hz]

theorem Equilibrium.MainResult.window_entropy (hm : Equilibrium.MainResult hx H d M ν A χ Φ)
    (hν : 0 < ν) (hd : 0 < d)
    (hp : MartingaleSolution P Y.history Y M a d ν A χ (U ∘ Y.base) (V ∘ Y.base))
    (hq : StationarySolution Q Y M a d ν A χ U V)
    (hi : P.map Y.initialDist = πD.toMeasure) (he : Q.map Y.initialDist = (TorusDist.recover Φ).toMeasure)
    (hf : klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure ≠ ∞)
    {s T : ℝ} (hs : 0 < s) (ht : 0 ≤ T) :
    P.map (Y.path hs T) = (Q.map (Y.path hs T)).withDensity
      (πD.toMeasure.rnDeriv (TorusDist.recover Φ).toMeasure ∘ DPath.startDist H s ht) ∧
    klDiv (P.map (Y.path hs T)) (Q.map (Y.path hs T)) =
      klDiv πD.toMeasure (TorusDist.recover Φ).toMeasure := by
  obtain ⟨_,_,_,_,_,P',Q',_,_,Z,_,_,_,_,_,_,_,hq',hp',hi',he',_,_,hr⟩ :=
    hm.realize_distributions hf
  have h₁ := ((hp.unique ha hd hν).law hp'.martingaleSolution (hi.trans hi'.symm)).1 s hs T ht
  have h₂ := ((hq.toFieldSolution.martingaleSolution.unique ha hd hν).law
    hq'.toFieldSolution.martingaleSolution (he.trans he'.symm)).1 s hs T ht
  rw [h₁,h₂]
  exact ⟨hr s hs T ht,FieldVersions.tilt_entropy hs ht he' (klDiv_ne_top_iff.mp hf).1
    (hr s hs T ht)⟩

end Kawasaki

