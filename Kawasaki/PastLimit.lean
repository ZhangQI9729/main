import Kawasaki.TestedMean

/-! Passing the martingale identity to a limiting past observation.
An event in the past may differ from a pullback by a null set. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)] {W : Type} [m : MeasurableSpace W]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ∀ n, Ω n → E} {Y : W → E}
    {M : ∀ n, ℝ → Ω n → ℝ} {N : ℝ → W → ℝ} {s t : ℝ}

def JointAt (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → E) (P : Measure W) [IsProbabilityMeasure P] (Y : W → E)
    (M : ∀ n, ℝ → Ω n → ℝ) (N : ℝ → W → ℝ) (t : ℝ) :=
  WeakLimit μ (fun n w => (X n w,M n t w)) P (fun w => (Y w,N t w)) ∧
    SecondBound μ (fun n => M n t)

theorem JointAt.l2 (h : JointAt μ X P Y M N t) :
    Integrable (fun w => (N t w)^2) P :=
  (h.1.continuous continuous_snd).square h.2

theorem JointAt.integrable (h : JointAt μ X P Y M N t) : Integrable (N t) P :=
  square_integrable h.1.limit.snd h.l2

theorem past_limit {𝓕 : ∀ n, Filtration ℝ (mΩ n)}
    (hm : ∀ n, Martingale (M n) (𝓕 n) (μ n))
    (hst : s ≤ t) (hx : ∀ n, Measurable[𝓕 n s] (X n))
    (hs : JointAt μ X P Y M N s) (ht : JointAt μ X P Y M N t)
    {A : Set W} {B : Set E} (hb : MeasurableSet B) (ha : A =ᵐ[P] Y ⁻¹' B) :
    (∫ w in A, N s w ∂P) = ∫ w in A, N t w ∂P := by
  rw [setIntegral_congr_set ha,setIntegral_congr_set ha]
  apply test_sets hs.1.limit.fst hs.integrable ht.integrable _ hb
  intro g hg hu
  have h₁ := tested_mean hs.1 hs.2 hg hu
  have h₂ := tested_mean ht.1 ht.2 hg hu
  exact tendsto_nhds_unique (h₁.congr fun n => martingale_test (hm n) hst (hx n) hg hu) h₂

end Kawasaki
