import Kawasaki.LyonsZheng

/-! Lyons--Zheng bound with the model's deterministic sector bounds. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.Kac
open JumpSystem
variable {I B Ω : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {k : Kac I} {β α a T p V U : ℝ} {hα : 0 < α} {m : ℤ}
    {e : B → I × I} {hm : |m| ≤ (Fintype.card I : ℤ)}
    {hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → Config I}

theorem heat_increments (h : Chain (k.heatStationary β e hα m hm hp) μ X)
    (ha : a ≤ T) (hr : 2 ≤ p) (hv : 0 ≤ V) (hu : 0 ≤ U)
    {f : Config I → ℝ} (hf : k.HeatBounds β e hα m f V U) :
    (∫ w, peak (increment X f a) a T w ^ p ∂μ) ≤
      lzCost p * (((T-a)*V)^(p/2) + (T-a)*V*U^(p-2)) := by
  have hs := stationary_sector (k := k) (β := β) h (fun _ => rfl) hm hp
  exact h.lyons_zheng f ha hr hv hu (hs.mono fun _ hw t => hf _ (hw t).1)
    (hs.mono fun _ hw t => hf _ (hw t).2)

end Kawasaki.Kac

