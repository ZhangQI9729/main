import Kawasaki.JumpFormIdentity

/-! The maximal linear martingale plus the optional square sum has moments of every finite order and a vanishing left tail. -/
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

def pastMass (θ δ : ℝ) (u : Grid N → ℝ) (T t : ℝ) (w : Ω) :=
  pastPeak (terminalM K β Q θ δ X u T) t w +
    h.sumFromPast exchangeMark (jumpPower (rowMark Ω K Q θ δ u T) 2) t w

omit h k in
theorem all_of_two {f : Ω → ℝ} (hi : ∀ q : ℝ, 2 ≤ q → MemLp f (ENNReal.ofReal q) μ) :
    AllLp μ f := by
  intro p hp
  exact (hi (max 2 p.toReal) (le_max_left _ _)).mono_exponent (by
    have he := ENNReal.ofReal_le_ofReal (le_max_right (2:ℝ) p.toReal)
    rwa [ENNReal.ofReal_toReal hp] at he)

theorem square_total (hu : centerVec u ∈ bandBox N) (T : ℝ) :
    AllLp μ (h.sumFromPast exchangeMark (jumpPower (rowMark Ω K Q θ δ u T) 2) T) := by
  obtain ⟨hs,hm⟩ := row_power_sum h k u T 2 (.inl rfl)
  have he := (all_of_two fun q hq => (square_peak h k hu hq T).2.1).add
    (bracket_control h k u T T)
  intro p hp
  refine (past_dominate (he p hp) (hm T le_rfl) ?_).1
  filter_upwards [hs,(square_peak h k hu (le_refl 2) T).1] with w hw hb
  rw [abs_of_nonneg (h.sum_square_pos exchangeMark hw le_rfl)]
  have hl := (le_abs_self _).trans (hb.le le_rfl)
  rw [squareM] at hl
  exact sub_le_iff_le_add.mp hl

theorem past_mass (hu : centerVec u ∈ bandBox N) (T : ℝ) :
    let M := terminalM K β Q θ δ X u T
    let F := rowMark Ω K Q θ δ u T
    let S := h.sumFromPast exchangeMark (jumpPower F 2)
    let U := h.sumFromPast exchangeMark (jumpPower F 3)
    let A := pastMass h θ δ u T
    AllLp μ (A T) ∧ ∀ᵐ w ∂μ,
      Tendsto (fun a => A a w) atBot (𝓝 0) ∧
      ∀ a ≤ T, 0 ≤ A a w ∧ A a w ≤ A T w ∧
        ∀ t ≤ a, |M t w| ≤ A a w ∧ |S t w| ≤ A a w ∧ |U t w| ≤ A a w := by
  intro M F S U A
  have hb := (terminal_peak h k hu (le_refl 2) T).1
  have hi := all_of_two fun q hq => (terminal_peak h k hu hq T).2.1
  have hr : 0 ≤ 4*(B*δ) := by have := k.hB; have := k.hd; positivity
  have hc : 4*(B*δ) ≤ 1 := by linarith [k.small]
  refine ⟨hi.add (square_total h k hu T),?_⟩
  filter_upwards [hb,row_squares h k u T] with w hw hS
  have he t (ht : t ≤ T) := h.past_powers exchangeMark hr (k.row_amplitude Ω hu T) hS ht
  have hs : h.sumsAt exchangeMark (jumpPower F 2) T w := (he _ le_rfl).1
  have hv := (hw.vanish (terminal_zero h k u T w)).add (h.sum_vanish exchangeMark hs)
  rw [add_zero] at hv
  refine ⟨hv,fun a ha => ?_⟩
  have hm := (hw.mono ha).1
  have hz := h.sum_square_pos exchangeMark hs ha
  refine ⟨add_nonneg hm.nonneg hz,
    add_le_add (hw.mono ha).2 (h.sum_square_le exchangeMark hs ha le_rfl),
    fun t ht => ⟨(hm.le ht).trans (le_add_of_nonneg_right hz),?_⟩⟩
  have ht' := ht.trans ha
  have ht₀ := h.sum_square_pos exchangeMark hs ht'
  have hle : S t w ≤ A a w := (h.sum_square_le exchangeMark hs ht ha).trans
    (le_add_of_nonneg_left hm.nonneg)
  exact ⟨(abs_of_nonneg ht₀).le.trans hle, (he t ht').2.2.trans
    ((mul_le_of_le_one_left ht₀ hc).trans hle)⟩

end Kawasaki.Auxiliary

