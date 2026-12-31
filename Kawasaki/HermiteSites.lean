import Kawasaki.RowMaximumLp

/-! Grid estimates for the maximal pointwise and terminal negative-regularity errors. -/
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
variable {ρ : Plane → ℝ}
variable (k : Critical K β Q δ m c B D r C)
include h k

theorem site_correction (H : Cutoff ρ) (hq : 2 ≤ q) {l : ℝ} (hl : l ≤ q)
    {u : Grid N → Grid N → ℝ}
    (hu : ∀ x, u x = pointRow x ∨ ∃ J : ℝ, 1 ≤ J ∧ u x = cutRow ρ J x)
    (T : ℝ) {j : ℕ} (hj : j = 2 ∨ j = 3) :
    let Y x := wickJumpError h 1 δ (u x) T j
    let P (w : Ω) := ‖fun x => pastPeak (Y x) T w‖
    let L := (Fintype.card (Grid N):ℝ)^q⁻¹ * (hermiteCost H D r B c q * δ * width N^8)
    MemLp P (ENNReal.ofReal l) μ ∧ lpNorm P (ENNReal.ofReal l) μ ≤ L ∧
    AEStronglyMeasurable (fun w x => Y x T w) μ ∧
    ∀ᵐ w ∂μ, ∀ t ≤ T, ‖fun x => Y x t w‖ ≤ P w := by
  intro Y P L
  have he (x) := errorHermite h k H hq x (hu x) T hj
  obtain ⟨hi,hb⟩ := lp_pi_cap (by linarith : 0 < q) (fun x => (he x).2.2)
  rw [← lpNorm_norm hi.aestronglyMeasurable] at hb
  obtain ⟨hm,hv⟩ := lp_downgrade hl hi.norm hb
  refine ⟨hm,hv,(aemeasurable_pi_lambda _ fun x =>
    ((he x).1 T le_rfl).aemeasurable).aestronglyMeasurable,?_⟩
  filter_upwards [ae_all_iff.mpr (fun x => (he x).2.1)] with w hw t ht
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro x
  apply le_trans _ (norm_le_pi_norm (fun y => pastPeak (Y y) T w) x)
  rw [norm_eq_abs,norm_eq_abs]
  exact ((hw x).le ht).trans (le_abs_self _)

theorem grid_correction (H : Cutoff ρ) (hq : 2 ≤ q) {l : ℝ} (hl : l ≤ q)
    {u : Grid N → Grid N → ℝ}
    (hu : ∀ x, u x = pointRow x ∨ ∃ J : ℝ, 1 ≤ J ∧ u x = cutRow ρ J x)
    (T : ℝ) {j : ℕ} (hj : j = 2 ∨ j = 3)
    (hL : 0 ≤ V) (hG : ∀ f : Grid N → ℝ, gn ρ (-s) f ≤ V*‖f‖) :
    let Y w := gn ρ (-s) (fun x => wickJumpError h 1 δ (u x) T j T w)
    MemLp Y (ENNReal.ofReal l) μ ∧ lpNorm Y (ENNReal.ofReal l) μ ≤
      V*((Fintype.card (Grid N):ℝ)^q⁻¹ * (hermiteCost H D r B c q * δ * width N^8)) := by
  intro Y
  obtain ⟨hi,hb,hm,he⟩ := site_correction h k H hq hl hu T hj
  have hg : AEStronglyMeasurable Y μ := (gn_cont _ _ _).comp_aestronglyMeasurable hm
  obtain ⟨hj',hv⟩ := past_dominate (hi.const_smul V) hg (he.mono fun w hw =>
    (abs_of_nonneg (gn_pos _ _ _)).le.trans ((hG _).trans
      (mul_le_mul_of_nonneg_left (hw T le_rfl) hL)))
  rw [lpNorm_const_smul,coe_nnnorm,norm_eq_abs,abs_of_nonneg hL] at hv
  exact ⟨hj',hv.trans (mul_le_mul_of_nonneg_left hb hL)⟩

end Kawasaki.Auxiliary

