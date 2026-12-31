import Kawasaki.RowSimplex

/-! The individual iterates converge in Lᵖ of the path supremum. The first iterate is the actual observed noise. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
open Chaos
variable {B D r a b q : ℝ} {u v : Grid N → ℝ} {p : ℕ}
    (h : Chain (K.auxStationary β hQ m hm hp) μ X)
open JumpSystem.Chain
variable (k : Scale K β θ Q δ m c B)
include h k

theorem iterated_limit (hu : centerVec u ∈ bandBox N) (T : ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) (hq : 0 < q) :
    let F := rowMark Ω K Q θ δ u T
    let Y := h.iterFromPast exchangeMark F j
    let Z a := h.iterated exchangeMark F a j
    (∀ᵐ w ∂μ, (∀ t < T, ContinuousWithinAt (fun r => Y r w) (Set.Ici t) t) ∧
      (∀ t ≤ T, ∃ z, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 z)) ∧
      TendstoUniformlyOn (fun a s => Z a s w) (fun s => Y s w) atBot (Set.Iic T)) ∧
    (∀ a ≤ T, AllLp μ (pastPeak (Z a-Y) T)) ∧
    Tendsto (fun a => eLpNorm (pastPeak (Z a-Y) T) (ENNReal.ofReal q) μ) atBot (𝓝 0) := by
  cases j with
  | zero => omega
  | succ j =>
    intro F Y Z
    have hv := iterated_uniform h k hu T hj hj'
    have hb := k.row_amplitude Ω hu T
    have hc : 0 ≤ 4*(B*δ) := by have := k.hB; have := k.hd; positivity
    have he (a) := h.ordered_envelope exchangeMark hc hb a j
    have hr (a) := Kac.aux_runs K β hQ m hm hp a
    have hp' (a) := h.ordered_pred exchangeMark hc hb
      (row_pred k.invariant h.past Q θ δ u T a) (hr a) j
    have hZ (a t) : AEStronglyMeasurable (Z a t) μ :=
      aestronglyMeasurable_const.mul (h.compensated_int exchangeMark
        (hp' a) (he a) (hr a) t).aestronglyMeasurable
    have hR (a t w) : ContinuousWithinAt (fun s => Z a s w) (Set.Ici t) t :=
      continuousWithinAt_const.mul (h.compensated_right exchangeMark (hp' a) (he a) t w)
    have hL (a t w) : ∃ z, Tendsto (fun s => Z a s w) (𝓝[<] t) (𝓝 z) :=
      ⟨_,(h.compensated_left exchangeMark (hp' a) (he a) t w).const_mul
        ((j+1).factorial:ℝ)⟩
    exact ⟨(hv.right hR).and ((hv.left hL).and hv.uniform),hv.lp hZ hR hq⟩

theorem iterated_one_noise (hu : centerVec u ∈ bandBox N) (T : ℝ) :
    ∀ᵐ w ∂μ, h.iterFromPast exchangeMark (rowMark Ω K Q θ δ u T) 1 T w =
      evaluate u (noise K δ (observed K β θ Q δ X T w)) := by
  filter_upwards [form_splits h k hu T (le_refl 1) (by decide)] with w hw
  rw [hw.1 T le_rfl,form_one,terminal_value]

theorem square_tail (hu : centerVec u ∈ bandBox N) (T : ℝ) (hq : 0 < q) :
    let S := h.sumFromPast exchangeMark (jumpPower (rowMark Ω K Q θ δ u T) 2)
    Tendsto (fun a => eLpNorm (S a) (ENNReal.ofReal q) μ) atBot (𝓝 0) := by
  intro S
  obtain ⟨he,hm⟩ := row_power_sum h k u T 2 (.inl rfl)
  apply (eLp_vanish (square_total h k hu T) hm _ (he.mono fun _ hw =>
    h.sum_vanish exchangeMark hw) hq).2
  filter_upwards [he] with w hw a ha
  rw [abs_of_nonneg (h.sum_square_pos exchangeMark hw ha)]
  exact h.sum_square_le exchangeMark hw ha le_rfl

end Kawasaki.Auxiliary

