import Kawasaki.MicroscopicLimit

/-! No vacuity in the quantification over microscopic realizations. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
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

theorem InitialChange.same {E : Type} [MeasurableSpace E] {Z : W → E}
    {π : ProbabilityMeasure E} (hm : Measurable Z) (hz : P.map Z = π.toMeasure) :
    InitialChange P P Z π := by
  obtain ⟨Q,hQ,h⟩ := initial_change (π := π) (μ := P) hm
    (by rw [hz])
  have he := h.entropy
  rw [hz,klDiv_self,klDiv_eq_zero_iff] at he
  exact he ▸ h

theorem Equilibrium.CommonLimit.arbitrary (hl : CommonLimit hx d id P Y) :
    MicroscopicLimit K β ha b d (fun n => (hx n).initialLaw) P Y :=
  (show ObservedLimit hx μ d id P Y from hl).arbitrary fun n =>
    InitialChange.same ((hx n).chain.measurable 0) ((hx n).marginal 0)

theorem Equilibrium.InitialBound.dynamics (hb : InitialBound hx π) :
    ∃ (γ : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (γ n))
      (Z : ∀ n, ℝ → Ω n → Config (Grid (size n)))
      (ℓ : ∀ n, (heatArray K β ha b n).Schedule),
      (∀ n, Chain (ℓ n) (γ n) (Z n)) ∧
      (∀ n, (ℓ n).Runs 0) ∧ (∀ n, (γ n).map (Z n 0) = (π n).toMeasure) := by
  obtain ⟨γ,hγ,hπ,_⟩ := hb.realize
  choose ℓ hr hg using fun n => (hx n).chain.change_initial (fun _ _ => rfl) (hπ n)
  refine ⟨γ,hγ,fun n => forwardPath (X n),ℓ,hg,hr,fun n => ?_⟩
  dsimp only
  rw [forward_eq _ le_rfl]
  exact (hπ n).init

end Kawasaki

