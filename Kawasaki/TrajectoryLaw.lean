import Kawasaki.FiniteTrajectory
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Existence of a process on all real times via compactness of the
space of probability measures on the compact product of finite sets.
We take its Borel σ-field here, not the smaller cylinder σ-field. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki

theorem OnPast.continuous {S : Type} [TopologicalSpace S] [DiscreteTopology S]
    {D : Finset ℝ} {s : ℝ} {H : (ℝ → S) → ℝ} (h : OnPast D s H) :
    Continuous H := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply tendsto_nhds_of_eventually_eq
  have he : ∀ᶠ v in 𝓝 w, ∀ t ∈ D, v t = w t := by
    rw [eventually_all_finset]
    intro t _
    exact (continuousAt_apply t w).eventually
      ((isOpen_discrete {w t}).eventually_mem (Set.mem_singleton _))
  exact he.mono fun v hv => h v w (fun t ht _ => hv t ht)

namespace JumpSystem

variable {S B : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}

structure RawChain (ℓ : J.Schedule) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ → Ω → S) : Prop where
  event : ∀ t x, MeasurableSet {w | X t w = x}
  laws : ∀ D : Finset ℝ, OnTimes ℓ D (fun H => ∫ w, H (fun t => X t w) ∂μ)

section BorelTrajectory
variable [TopologicalSpace S] [DiscreteTopology S]
local instance pathMeasurable : MeasurableSpace (ℝ → S) := borel (ℝ → S)
local instance pathBorel : BorelSpace (ℝ → S) := ⟨rfl⟩

def Atoms.law (A : Atoms S) : ProbabilityMeasure (ℝ → S) := by
  let μ := Measure.sum fun i => ENNReal.ofReal (A.p i) • Measure.dirac (A.w i)
  have he : μ Set.univ = 1 := by
    unfold μ
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => A.nonneg i),A.total,ENNReal.ofReal_one]
  exact ⟨μ,isProbabilityMeasure_iff.mpr he⟩

theorem Atoms.law_eval (A : Atoms S) {H : (ℝ → S) → ℝ} (h : Continuous H) :
    ∫ w, H w ∂(A.law : Measure (ℝ → S)) = A.avg H := by
  have hi : Integrable H (A.law : Measure (ℝ → S)) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold law at hi ⊢
  rw [ProbabilityMeasure.coe_mk] at hi ⊢
  rw [integral_sum_measure hi,tsum_fintype]
  apply sum_congr rfl; intro i _
  rw [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (A.nonneg i)]

omit [DiscreteTopology S] in
theorem continuous_law_eval {H : (ℝ → S) → ℝ} (h : Continuous H) :
    Continuous (fun μ : ProbabilityMeasure (ℝ → S) => ∫ w, H w ∂(μ : Measure (ℝ → S))) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨H,h⟩)

omit [Fintype S] in
theorem continuous_state (f : S → ℝ) (t : ℝ) :
    Continuous (fun w : ℝ → S => f (w t)) :=
  (continuous_of_discreteTopology (f := f)).comp (continuous_apply t)

def lawSet (ℓ : J.Schedule) (D : Finset ℝ) : Set (ProbabilityMeasure (ℝ → S)) :=
  {μ | OnTimes ℓ D (fun H => ∫ w, H w ∂(μ : Measure (ℝ → S)))}

theorem closed_lawSet (ℓ : J.Schedule) (D : Finset ℝ) : IsClosed (lawSet ℓ D) := by
  apply isClosed_of_closure_subset
  intro μ hμ
  constructor
  · intro t ht f
    exact closure_minimal (s := lawSet ℓ D) (fun _ h => h.marginal t ht f)
      (isClosed_eq (continuous_law_eval (continuous_state f t)) continuous_const) hμ
  · intro s hs t ht hst H hH f
    exact closure_minimal (s := lawSet ℓ D) (fun _ h => h.markov s hs t ht hst H hH f)
      (isClosed_eq (continuous_law_eval (hH.continuous.mul (continuous_state f t)))
        (continuous_law_eval (hH.continuous.mul (continuous_state _ s)))) hμ

theorem lawSet_nonempty (ℓ : J.Schedule) (D : Finset ℝ) : (lawSet ℓ D).Nonempty := by
  classical
  obtain ⟨A,h⟩ := Atoms.realize ℓ D
  refine ⟨A.law,?_⟩
  constructor
  · intro t ht f
    exact (A.law_eval (continuous_state f t)).trans (h.marginal t ht f)
  · intro s hs t ht hst H hH f
    exact (A.law_eval (hH.continuous.mul (continuous_state f t))).trans
      ((h.markov s hs t ht hst H hH f).trans
        (A.law_eval (hH.continuous.mul (continuous_state _ s))).symm)

theorem trajectory_law (ℓ : J.Schedule) :
    ∃ μ : ProbabilityMeasure (ℝ → S), RawChain ℓ (μ : Measure (ℝ → S)) (fun t w => w t) := by
  have he (U : Finset (Finset ℝ)) :
      (Set.univ ∩ ⋂ D ∈ U, lawSet ℓ D).Nonempty := by
    obtain ⟨μ,hμ⟩ := lawSet_nonempty ℓ (U.biUnion id)
    exact ⟨μ,Set.mem_univ _,Set.mem_iInter₂.mpr fun D hD =>
      OnTimes.subset hμ (subset_biUnion_of_mem id hD)⟩
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.inter_iInter_nonempty (lawSet ℓ) (closed_lawSet ℓ) he
  refine ⟨μ,?_,fun D => Set.mem_iInter.mp hμ D⟩
  intro t x
  change MeasurableSet ((fun w : ℝ → S => w t) ⁻¹' {x})
  exact ((isOpen_discrete {x}).preimage (continuous_apply t)).measurableSet

end BorelTrajectory

theorem raw_exists (ℓ : J.Schedule) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → S),
      IsProbabilityMeasure μ ∧ RawChain ℓ μ X := by
  letI : TopologicalSpace S := ⊥
  letI : DiscreteTopology S := ⟨rfl⟩
  letI : MeasurableSpace (ℝ → S) := pathMeasurable
  obtain ⟨μ,hμ⟩ := trajectory_law ℓ
  exact ⟨ℝ → S,inferInstance,μ,_,inferInstance,hμ⟩

end JumpSystem
end Kawasaki
