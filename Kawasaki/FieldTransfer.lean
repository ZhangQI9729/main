import Kawasaki.TiltOccupation
import Kawasaki.CanonicalStart

/-! Transfer on arbitrary microscopic probability spaces for all finite horizons. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {T : ℝ} {Λ : ℕ → Type} [∀ n, MeasurableSpace (Λ n)] {γ : ∀ n, Measure (Λ n)}
    [∀ n, IsProbabilityMeasure (γ n)] {Z : ∀ n, ℝ → Λ n → Config (Grid (size n))}
    {ℓ : ∀ n, (heatArray K β ha b n).Schedule}

theorem Equilibrium.FieldEstimates.transfer (h : FieldEstimates hx H d M ν A χ)
    (hb : InitialBound hx π) (hz : ∀ n, Chain (ℓ n) (γ n) (Z n))
    (hr : ∀ n, (ℓ n).Runs 0) (hi : ∀ n, (γ n).map (Z n 0) = (π n).toMeasure) (ht : 0 ≤ T) :
    (∀ s : ℝ, 0 < s →
      TightFamily γ (fun n => (hz n).window T (observedField H (-s) K d b n))) ∧
    LatticeBracket γ Z K β ha d b T ∧
    LatticeDrift γ Z K β ha ρ (wickScale a d ν) d b ν A χ T := by
  obtain ⟨η,hη,hc,_,he⟩ := hb.realize
  refine ⟨?_,?_,?_⟩
  · intro s hs ε hε
    have htight := h.tight s T hs ht
    obtain ⟨C,hC,hb'⟩ := he.tight htight.tight ε hε
    refine ⟨C,hC,fun n => ?_⟩
    have heq := (hx n).chain.tilt_window (hz n) (fun _ _ => rfl)
      (hr n) (hc n) (hi n) ht (observedField H (-s) K d b n)
    have he' := congrArg (fun P => P.real (Cᶜ)) heq
    simp only [measureReal_def,Measure.map_apply ((hz n).measurable_window ht _)
      hC.measurableSet.compl,Measure.map_apply ((hx n).chain.measurable_window ht _)
      hC.measurableSet.compl] at he'
    exact he'.symm.le.trans (hb' n)
  · intro p q δ hδ
    have hu := he.transfer id (fun n => discrepancy T δ
      (bracketArray (heatArray K β ha b) X (p.grid K d b) (q.grid K d b) n)
      (fun t _ => t*p.energy q a d)) (h.bracket T ht p q δ hδ)
    exact hu.congr fun n => (hx n).chain.tilt_bracket (hz n) (fun _ _ => rfl)
      (hr n) (hc n) (hi n) ht _ _ _ _
  · intro p δ hδ
    let err (i : ℕ × ℕ) := (K i.2).generatorError ρ (wickScale a d ν) (β i.2)
      ha d b ν A χ p.support p.z i.1
    have hu := he.transfer Prod.snd (fun i : ℕ × ℕ =>
      {w | δ < peak (occupation (X i.2) (err i) 0) 0 T w}) (h.drift T ht p δ hδ)
    exact hu.congr fun i => (hx i.2).chain.tilt_peak (hz i.2) (fun _ _ => rfl)
      (hr i.2) (hc i.2) (hi i.2) ht _ _

end Kawasaki

