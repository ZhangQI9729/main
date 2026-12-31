import Kawasaki.SingleSimplex

/-! Absolute convergence and vanishing past tails of the cubed jumps. -/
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

theorem cubic_tail (hu : centerVec u ∈ bandBox N) (T : ℝ) (hq : 0 < q) :
    let F := rowMark Ω K Q θ δ u T
    let G : Marked Ω (Grid N × Grid N) := fun s w i => |F s w i|^3
    let S := h.sumFromPast exchangeMark (jumpPower F 2)
    let U := h.sumFromPast exchangeMark G
    (∀ᵐ w ∂μ, ∀ t ≤ T, h.sumsAt exchangeMark G t w ∧ |U t w| ≤ 4*(B*δ)*S t w) ∧
    (∀ a ≤ T, AllLp μ (U a)) ∧
    Tendsto (fun a => eLpNorm (U a) (ENNReal.ofReal q) μ) atBot (𝓝 0) := by
  intro F G S U
  have hc : 0 ≤ 4*(B*δ) := by have := k.hB; have := k.hd; positivity
  have hb : MarkBound F (4*(B*δ)) := k.row_amplitude Ω hu T
  have he : ∀ᵐ w ∂μ, ∀ t ≤ T, h.sumsAt exchangeMark G t w ∧ |U t w| ≤ 4*(B*δ)*S t w := by
    filter_upwards [row_squares h k u T] with w hw t ht
    apply h.signed_sums exchangeMark _ _ hc (fun _ _ => sq_nonneg _)
    · obtain ⟨L,hL⟩ := hw
      refine ⟨L,?_⟩
      rintro _ ⟨a,rfl⟩
      exact (h.square_mono exchangeMark F a w ht).trans (hL (Set.mem_range_self a))
    · intro s i
      dsimp [G,jumpPower]
      rw [abs_of_nonneg (by positivity : 0 ≤ |F s w i|^3),pow_succ',sq_abs]
      exact mul_le_mul_of_nonneg_right (hb _ _ _) (sq_nonneg _)
  have hv := he.mono fun _ hw => (hw T le_rfl).1
  refine ⟨he,eLp_vanish (square_total h k hu T) ?_ ?_ (hv.mono fun _ hw =>
    h.sum_vanish exchangeMark hw) hq⟩
  · intro a ha
    refine h.sum_measurable exchangeMark ?_ (C := (4*(B*δ))^3) ?_
      (Kac.aux_runs K β hQ m hm hp) hv ha
    · intro b i
      exact (row_pred k.invariant h.past Q θ δ u T b i).comp
        ((continuous_id.abs.pow 3).measurable)
    · intro s w i
      dsimp [G]
      rw [abs_of_nonneg (by positivity : 0 ≤ |F s w i|^3)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb _ _ _) _
  · filter_upwards [he,(row_power_sum h k u T 2 (.inl rfl)).1] with w hw hs a ha
    exact (hw a ha).2.trans ((mul_le_of_le_one_left
      (h.sum_square_pos exchangeMark hs ha) (by linarith [k.small])).trans
      (h.sum_square_le exchangeMark hs ha le_rfl))

end Kawasaki.Auxiliary

