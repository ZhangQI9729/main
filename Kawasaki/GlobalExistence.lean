import Kawasaki.Sectors
import Kawasaki.InitialExistence

/-! p:unique(iii) for every real mean. Choose the lattice range to
realize the prescribed positive diffusion. The stationary solution
is constructed first. No entropy hypothesis is needed for this tilt. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem Asymptotics
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}


def GlobalExistence (H : Cutoff ρ) (M a d ν A χ : ℝ) :=
  PathwiseField H M a d ν A χ ∧ UniqueFieldLaw H M a d ν A χ ∧
  ∃ (Φ : ProbabilityMeasure Spectrum) (W : Type) (_ : MeasurableSpace W)
    (Q : Measure W) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W) (U V : WickMap H),
    Wick.Canonical M a d ν A χ Φ ∧ Q.map Y.initial = Φ ∧ StationarySolution Q Y M a d ν A χ U V ∧
    ∀ π : ProbabilityMeasure Spectrum, π.toMeasure ≪ Φ.toMeasure →
      ∃ P : Measure W, IsProbabilityMeasure P ∧ InitialChange Q P Y.initial π ∧
        FieldSolution P Y M a d ν A χ U V

theorem Equilibrium.MainResult.global {Φ : ProbabilityMeasure Spectrum}
    (h : Equilibrium.MainResult hx H d M ν A χ Φ) (hg : Wick.Canonical M a d ν A χ Φ) :
    GlobalExistence H M a d ν A χ := by
  obtain ⟨W,mW,Q,hQ,Y,U,V,hs,hi,_⟩ := h.equilibrium
  exact ⟨h.pathwise,h.unique,Φ,W,mW,Q,hQ,Y,U,V,hg,hi,hs,
    fun _ hπ => hs.toFieldSolution.existence_ac hi hπ⟩

theorem RadialProfile.positive_second (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) :
    0 < moment2 F := by
  obtain ⟨N,K,m,hn,_,_,_,hk⟩ := h.sampled_sectors 0 zero_lt_one zero_lt_one
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hd := h.diffusion_positive hf hn zero_lt_one zero_lt_one zero_lt_one
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (Eventually.of_forall hk)
  norm_num at hd
  linarith

theorem global_existence (H : Cutoff ρ) (M A : ℝ) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (hr : χ = d^2/(6*a) ∨ (χ = 0 ∧ A < 4*Real.pi^2*ν)) :
    GlobalExistence H M a d ν A χ := by
  obtain ⟨P,hP,hs⟩ := annulus_exists
  have h := hP.toRadialProfile
  have hm := h.positive_second hs
  let g := Real.sqrt (moment2 P/(4*a*ν))
  have hg : 0 < g := by unfold g; positivity
  have he : moment2 P/(4*a*g^2) = ν := by
    rw [show g^2 = moment2 P/(4*a*ν) from Real.sq_sqrt (by positivity)]
    field_simp
  rcases hr with rfl|⟨rfl,hA⟩
  · obtain ⟨N,K,m,hn,hv,hp,h₀,hk⟩ := h.sampled_sectors M hd hg
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    let β n := criticalBeta (mesh (N n)) (accel a (1/2) (mesh (N n)))
      (amplitude d (1/2) (mesh (N n))) ((K n).counterterm d (1/2)) A
    have ht : TemperatureRegime N K β a d (1/2) (moment2 P / (4*a*g^2)) A :=
      Or.inl ⟨rfl,Eventually.of_forall fun n => rfl⟩
    obtain ⟨Ω,mΩ,μ,hμ,X,hx,Φ,hg',hl⟩ := dynamical_limit h hs H hn ha hd hg hv hp h₀
      (Eventually.of_forall hk) ht
    simpa only [he,coupling,if_true] using hl.global hg'
  obtain ⟨N,K,m,hn,hv,hp,h₀,hk⟩ := h.sampled_sectors M hd hg
    (by norm_num : (0:ℝ) < 3/4) (by norm_num)
  let β n := 1+2*A*accel a (3/4) (mesh (N n))/(mesh (N n))^2
  have ht : TemperatureRegime N K β a d (3/4) (moment2 P / (4*a*g^2)) A := by
    refine Or.inr ⟨by norm_num,by norm_num,he.symm ▸ hA,?_⟩
    simp only [β,sub_self]
    exact isLittleO_zero _ _
  obtain ⟨Ω,mΩ,μ,hμ,X,hx,Φ,hg',hl⟩ := dynamical_limit h hs H hn ha hd hg hv hp h₀
    (Eventually.of_forall hk) ht
  simpa only [he,coupling,if_neg (show (3:ℝ)/4 ≠ 1/2 by norm_num)] using hl.global hg'

end Kawasaki
