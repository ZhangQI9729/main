import Kawasaki.InitialFourier
import Kawasaki.Canonical

/-! Exact identification of the microscopic initial Gibbs law and
realization on one sample space for any e:init data. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ η : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {D ν A χ : ℝ} {φ : ℕ → ℕ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : FieldVersions H W}
namespace Equilibrium
section One
variable {N : ℕ} {J : Kac (Grid N)} {β₀ : ℝ} {m₀ : ℤ} {Z : ℝ → W → Config (Grid N)}
    (h : Equilibrium J β₀ m₀ ha b P Z)

def initialLaw := J.canonical β₀ m₀ h.valid h.parity

theorem marginal (t : ℝ) : P.map (Z t) = h.initialLaw.toMeasure := by
  ext A hA
  have hm := h.chain.measurable t
  have he : (∫ σ, A.indicator (fun _ => (1:ℝ)) σ ∂P.map (Z t)) =
      ∫ σ, A.indicator (fun _ => (1:ℝ)) σ ∂h.initialLaw.toMeasure := by
    rw [integral_map hm.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable,
      initialLaw,Kac.canonical_integral]
    exact h.chain.marginal t _
  rw [integral_indicator hA,integral_indicator hA,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

end One

variable {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {π₀ : ProbabilityMeasure Spectrum}

def InitialBound (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))) :=
  BoundedEntropy (Ω := fun n => Config (Grid (size n))) (fun n => (π n).toMeasure)
    (fun n => (hx n).initialLaw.toMeasure)

theorem InitialBound.realize (h : InitialBound hx π) :
    ∃ η : ∀ n, Measure (Ω n), (∀ n, IsProbabilityMeasure (η n)) ∧
      (∀ n, InitialChange (μ n) (η n) (X n 0) (π n)) ∧
      (∀ n, klDiv (η n) (μ n) = klDiv (π n).toMeasure (hx n).initialLaw.toMeasure) ∧
      BoundedEntropy η μ := by
  obtain ⟨R,hR,he⟩ := h
  have hac (n) : (π n).toMeasure ≪ (μ n).map (X n 0) := by
    rw [(hx n).marginal]
    exact (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top hR (he n))).1
  choose η hη hπ using fun n => initial_change ((hx n).chain.measurable 0) (π := π n) (hac n)
  have hk (n) := (hπ n).entropy.trans (congrArg (klDiv (π n).toMeasure) ((hx n).marginal 0))
  exact ⟨η,hη,hπ,hk,R,hR,fun n => (hk n).le.trans (he n)⟩

theorem TwoLaws.initial (hl : TwoLaws hx η d φ P Q Y)
    (he : BoundedEntropy η μ) (hπ : ∀ n, InitialChange (μ n) (η n) (X n 0) (π n))
    (hi : InitialFourier π K d b π₀) :
    P.map Y.initial = π₀ ∧ (∀ᵐ x ∂π₀.toMeasure, x ∈ allNegative H) ∧
    klDiv π₀.toMeasure (Q.map Y.initial) ≤ klDiv P Q ∧
    klDiv π₀.toMeasure (Q.map Y.initial) ≠ ∞ := by
  have h0 := hl.tilted.initial hl.sub.tendsto_atTop hi (fun n => (hπ n).init)
  have hK := entropy_map_le (P := P) (Q := Q) Y.initial_meas
  rw [h0] at hK
  refine ⟨h0,?_,hK,ne_top_of_le_ne_top (hl.finite he) hK⟩
  rw [← h0]
  exact (ae_map_iff Y.initial_meas.aemeasurable (allNegative_meas H)).mpr
    (ae_of_all _ Y.initial_support)

end Equilibrium
end Kawasaki
