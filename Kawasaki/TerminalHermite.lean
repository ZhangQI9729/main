import Kawasaki.PastHermite
import Kawasaki.TerminalMartingale

/-! The jump correction identities of §4 for the actual two-sided auxiliary chain, simultaneously up to the terminal time. -/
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

def rowMark (Ω : Type) (K : Kac (Grid N)) (Q θ δ : ℝ) (u : Grid N → ℝ) (T : ℝ) :=
  spinMark (terminalMark Ω K Q θ δ u T)

theorem row_pred (hk : K.TranslationInvariant) (𝓕 : Filtration ℝ mΩ)
    (Q θ δ : ℝ) (u : Grid N → ℝ) (T a : ℝ) :
    PredictableMark 𝓕 a (rowMark Ω K Q θ δ u T) :=
  spinMark_pred (marker_pred 𝓕 hk _ _ _ _ _ _)

variable (k : Scale K β θ Q δ m c B)
include h k

theorem row_squares (u : Grid N → ℝ) (T : ℝ) :
    let F := rowMark Ω K Q θ δ u T
    ∀ᵐ w ∂μ, BddAbove (Set.range fun a => h.jumping exchangeMark (jumpPower F 2) a T w) := by
  intro F
  obtain ⟨L,hL,hb⟩ := marker_bound Ω k.invariant k.stable δ u T
  apply h.ae_bdd_jumping exchangeMark (C := (4*L)^2) _ _ (fun _ _ _ => sq_nonneg _)
    (Kac.aux_runs _ _ _ _ _ _) (bracket_control h k u T T).integrable
  · intro a ha w
    change (K.auxSystem β hQ).compensating X exchangeMark
      (fun t w i => spinMark (terminalMark Ω K Q θ δ u T) t w i ^ 2) a T w ≤ _
    rw [← bracket_increment h k u ha le_rfl]
    exact sub_le_self _ (integral_nonneg fun _ => bracket_pos _ _ hQ _ _)
  · intro a i
    exact (row_pred k.invariant h.past Q θ δ u T a i).comp ((continuous_id.pow 2).measurable)
  · intro s w i
    change |F s w i ^ 2| ≤ _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (spinMark_bound hb _ _ _) _

theorem terminal_hermite (u : Grid N → ℝ) (T : ℝ)
    (hR : 0 ≤ R) (hb : MarkBound (rowMark Ω K Q θ δ u T) R) :
    let F := rowMark Ω K Q θ δ u T
    let M := terminalM K β Q θ δ X u T
    let I := h.iterFromPast exchangeMark F
    let S := h.sumFromPast exchangeMark (jumpPower F 2)
    let U := h.sumFromPast exchangeMark (jumpPower F 3)
    ∀ᵐ w ∂μ, ∀ t ≤ T, ∀ V : ℝ,
      (∀ j : ℕ, j ≤ 3 → Tendsto (fun a => h.iterated exchangeMark F a j t w)
        atBot (𝓝 (I j t w))) ∧
      H 2 (M t w) V - I 2 t w = S t w - V ∧
      H 3 (M t w) V - I 3 t w = 3*M t w*(S t w - V) - 2*U t w ∧
      |U t w| ≤ R*S t w := by
  intro F M I S U
  filter_upwards [terminal_integral h k u T,row_squares h k u T] with w hw hs t ht V
  exact h.jump_hermite exchangeMark hR hb (row_pred k.invariant h.past Q θ δ u T)
    (Kac.aux_runs _ _ _ _ _ _) hs ht (hw t ht) V

end Kawasaki.Auxiliary

