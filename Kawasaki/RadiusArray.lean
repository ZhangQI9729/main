import Kawasaki.RadiusTail

/-! Bound the real-cutoff error for a finite microscopic array using only the integer estimate and the true limiting marginal. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {D M s a d ν A χ p T : ℝ} {m : ℕ}
    {W : Type} [MeasurableSpace W] {P Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ γ : Measure (Little H (-1))} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {Y : FieldVersions H W} {U V : WickMap H} {F : Little H (-1) → Little H (-s)}
    {r : ℕ → ℝ} {Φ : ProbabilityMeasure Spectrum}
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, Finite (Ω n)]
    [∀ n, MeasurableSingletonClass (Ω n)] {η : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (η n)] {X : ∀ n, Ω n → Little H (-1)}
    {Z : W → Little H (-1)} {L : ∀ n, Ω n → Little H (-s)}

theorem RadiusLimits.array (hr : RadiusLimits (P.map Z) D m F)
    (hf : WickVersion (P.map Z) D m F)
    (hl : WeakLimit η X P Z)
    (hu : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ n, (∫ w, ‖X n w‖^k ∂η n) ≤ C)
    (hp : 1 ≤ p)
    (hn : Tendsto (fun i => limsup (fun n =>
      eLpNorm (L n - wickField H (-1) (-s) D m i ∘ X n) (ENNReal.ofReal p) (η n))
        atTop) atTop (𝓝 0)) (b : Bool) :
    Tendsto (fun R => limsup (fun n =>
      eLpNorm (L n - radiusCut H s D m b R ∘ X n) (ENNReal.ofReal p) (η n))
        atTop) atTop (𝓝 0) := by
  let f := fun i : ℕ => radiusCut H s D m false i
  let g := radiusCut H s D m b
  have he : f = wickField H (-1) (-s) D m := by
    funext i x
    simp only [f,radiusCut,powerAt_nat]
    exact smooth_power H _ _ _ _ i x
  haveI := Measure.isProbabilityMeasure_map (μ := P) hl.limit.aemeasurable
  have ht : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine cutoff_triangle (X := X) (A := L) (f := f) (g := g)
    (u := fun i R => eLpNorm (f i - g R) (ENNReal.ofReal p) (P.map Z))
    ht (he.symm ▸ hn) ?_ (hr.tail hf b hp)
  intro i R
  obtain ⟨hc,B,hB,hb⟩ := radius_difference H s D m false b i R
  exact hl.polynomial_elp hu hc hB hb (zero_lt_one.trans_le hp)
    (((hr.1 false i).sub (hr.1 b R)) _ ENNReal.ofReal_ne_top)

end Kawasaki.Wick

