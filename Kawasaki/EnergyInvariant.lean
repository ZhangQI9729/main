import Kawasaki.EnergySemigroup

/-! The position law of the stationary solution is invariant under the energy kernel. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction
variable {X : ℝ → W → Phase} {E : Evolution H M D ν A χ σ T}
  {μ : Measure Phase} {Φ : ProbabilityMeasure Spectrum}

theorem kernel_test {κ : Kernel Phase Phase} {f : Phase → ℝ}
    (hi : Integrable f (κ ∘ₘ μ)) :
    (∫ x, f x ∂(κ ∘ₘ μ)) = ∫ x, (∫ y, f y ∂κ x) ∂μ := by
  have he : (κ ∘ₖ Kernel.const Unit μ) () = κ ∘ₘ μ := by rw [Kernel.comp_apply,Kernel.const_apply]
  rw [← he] at hi ⊢
  exact Kernel.integral_comp hi

variable [IsProbabilityMeasure P]
theorem RestartLaw.propagate (h : RestartLaw P 𝓕 X E)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) :
    E.transition ∘ₘ P.map (X 0) = P.map (X T) := by
  apply law_ext
  intro f
  rw [kernel_test (f.integrable _),
    integral_map ((hm _ E.G.ht).mono (𝓕.le _) le_rfl).aemeasurable f.continuous.aestronglyMeasurable]
  simpa only [show ∀ x, (1 : Phase →ᵇ ℝ) x = 1 from fun _ => rfl,one_mul] using (h.first hm 1 f).symm

theorem RestartLaw.invariant (h : RestartLaw P 𝓕 X E)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) (hr : ReversibleLaw P X)
    (hi : P.map (X 0) = μ) :
    E.transition ∘ₘ μ = μ := by
  rw [← hi,h.propagate hm,hr.marginal T E.G.ht]

structure Family (H : Cutoff ρ) (M D ν A χ σ : ℝ) where
  atTime : ∀ t : ℝ, 0 ≤ t → Evolution H M D ν A χ σ t
  compose : ∀ {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t),
    (atTime (s+t) (add_nonneg hs ht)).transition =
      (atTime t ht).transition ∘ₖ (atTime s hs).transition

namespace Family
variable (F : Family H M D ν A χ σ)

def kernel (t : ℝ≥0) := (F.atTime t t.property).transition
instance (t : ℝ≥0) : IsMarkovKernel (F.kernel t) := Evolution.markov _

theorem start : F.kernel 0 = Kernel.id := Kernel.ext ((F.atTime 0 le_rfl).zero)

theorem add (s t : ℝ≥0) : F.kernel (s+t) = F.kernel t ∘ₖ F.kernel s :=
  F.compose s.property t.property

def Invariant (μ : Measure Phase) := ∀ t : ℝ≥0, F.kernel t ∘ₘ μ = μ

def Realizes (P : Measure W) (𝓕 : Filtration ℝ mW) (X : ℝ → W → Phase) :=
  ∀ t : ℝ, ∀ ht : 0 ≤ t, RestartLaw P 𝓕 X (F.atTime t ht)

theorem invariant (h : F.Realizes P 𝓕 X) (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t))
    (hr : ReversibleLaw P X) (hi : P.map (X 0) = μ) : F.Invariant μ :=
  fun t => (h t t.property).invariant hm hr hi

end Family

theorem family_exists (hn : 0 < ν) (hc : 0 ≤ χ) (h : StationarySolution P Y M a d ν A χ U V)
    (hp : (P.map (position Y 0)).IsOpenPosMeasure) :
    ∃ F : Family H M (wickScale a d ν) ν A χ (1/(a*d^2)),
      F.Realizes P Y.history (position Y) := by
  choose E he using fun t (ht : 0 ≤ t) => evolution_exists ht hn hc h hp
  exact ⟨⟨E,fun hs ht => semigroup (fun t _ => position_adapted Y t) (he _ hs)
    (he _ ht) (he _ (add_nonneg hs ht)) hp⟩,he⟩

end Kawasaki.Energy

