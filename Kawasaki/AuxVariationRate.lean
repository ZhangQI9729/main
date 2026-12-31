import Kawasaki.AuxIntegral

/-! Predictable variation rate and the deterministic control measure
for the auxiliary chain. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki
open JumpSystem

namespace JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I} {a : ℝ}

theorem charge_nonneg (J : JumpSystem S B) (label : S → S → I)
    (x : S) {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ J.charge label x v :=
  sum_nonneg fun i _ => mul_nonneg (intensity_nonneg _ _ _ _) (hv i)

theorem compensating_nonneg (J : JumpSystem S B) (X : ℝ → Ω → S) (label : S → S → I)
    (hf : ∀ t w i, 0 ≤ F t w i) (a t : ℝ) (w : Ω) :
    0 ≤ J.compensating X label F a t w := integral_nonneg fun r => J.charge_nonneg _ _ (hf r w)

theorem Chain.compensating_mono (h : Chain ℓ μ X) (label : S → S → I)
    (hf : PredictableMark h.past a F) (he : LocalEnvelope μ a F)
    (hp : ∀ t w i, 0 ≤ F t w i) (w : Ω) :
    Monotone (fun t => J.compensating X label F a t w) := by
  intro u t hut
  dsimp only
  by_cases hu : a ≤ u
  · rw [h.compensating_add label hf (he t (hu.trans hut)) hu hut]
    exact le_add_of_nonneg_right (J.compensating_nonneg _ _ hp _ _ _)
  rw [compensating_before J X label F (le_of_not_ge hu)]
  exact J.compensating_nonneg _ _ hp _ _ _

end JumpSystem

namespace Kac
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] {β Q a : ℝ}
    {k : Kac I} {hQ : 0 ≤ Q} {m : ℤ}
    {hm : |m| ≤ (Fintype.card I : ℤ)} {hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → Config I}
    (h : Chain (k.auxStationary β hQ m hm hp) μ X)

theorem aux_bounds (hβ : |β| ≤ 2) (hm' : |(m:ℝ)/Fintype.card I| ≤ 1/2) :
    ∀ᵐ w ∂μ, ∀ t, (∀ p, (k.auxSystem β hQ).intensity exchangeMark (h.leftState t w) p ≤
      Q/(Fintype.card I * auxFloor)) ∧
    ∀ v : I → ℝ, k.auxBracket β Q (h.leftState t w) v ≤
      (8/auxFloor)*Q*(∑ z, centerVec v z ^ 2) := by
  filter_upwards [stationary_sector (k := k) (β := β) h (fun _ => rfl) hm hp] with w hw t
  have hs : |spinMean (h.leftState t w)| ≤ 1/2 := by rw [spinMean,(hw t).2]; exact hm'
  exact ⟨k.aux_intensity_le β hQ _ hβ hs,fun v => k.auxBracket_le _ v β Q hQ hβ hs⟩

omit [IsProbabilityMeasure μ] in
theorem aux_rate_pred {u : Marked Ω I} (hu : PredictableMark h.past a u) :
    Pred h.past a (fun t w => k.auxBracket β Q (if t = a then X a w else h.leftState t w) (u t w)) := by
  have ht (x y : I) : Pred h.past a (fun t w => k.auxRate β
      (if t = a then X a w else h.leftState t w) x y) :=
    (pred_iff _ _ _).mpr (h.preState_predictable a (fun σ => k.auxRate β σ x y))
  exact (Pred.const (4*Q)).mul (Pred.finset univ fun x _ => Pred.finset univ fun y _ =>
    (ht x y).mul (((hu x).sub (hu y)).comp (measurable_id.pow_const (2:ℕ))))

end Kac
end Kawasaki

