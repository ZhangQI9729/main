import Kawasaki.SimplexSize

/-! The iterated maximal inequality (nested) at any lower integration endpoint, for arbitrary finite sums of pure tensors. -/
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
variable {ι : Type} [Fintype ι] {F : ι → JumpDomain N → ℝ}
    {U : ι → Grid N → ℝ}

def simplexPrice (q : ℝ) (j : ℕ) := ((maximalCost q)^q⁻¹)^j

omit h k in
theorem simplexPrice_pos (hq : 2 ≤ q) (j : ℕ) : 0 < simplexPrice q j :=
  pow_pos (rpow_pos_of_pos (maximalCost_pos hq) _) j

theorem nested (hq : 2 ≤ q) (ha : a ≤ T) (hR : 0 ≤ R) (hb : ∀ i z, |F i z| ≤ R)
    (hf : Nested.Family (upsilon N Q T) q F) (j : ℕ) (d : ι → ℝ) :
    let U i := detMark Ω (F i)
    let P := peak (h.simplex exchangeMark U d a j) a T
    MemLp P (ENNReal.ofReal q) μ ∧ lpNorm P (ENNReal.ofReal q) μ ≤
      simplexPrice q j * Nested.budget (upsilon N Q T) q F j d := by
  have hr := Kac.aux_runs K β hQ m hm hp a
  have hp : 0 < q := by linarith
  induction j generalizing d with
  | zero =>
    intro U P
    obtain ⟨hi,he⟩ := h.simplex_zero exchangeMark hp ha U d
    exact ⟨hi,he.le.trans_eq (by rw [Nested.budget_zero,simplexPrice,pow_zero,_root_.one_mul])⟩
  | succ j ih =>
    intro U P
    have hg i : MarkBound (U i) R := fun _ _ _ => hb _ _
    have hm' i : PredictableMark h.past a (U i) := det_pred (hf.meas i) _ _
    have hy := h.combo_pred exchangeMark hR hg hm' hr d j
    obtain ⟨Y,hY,_,hZ⟩ := h.combo_bound exchangeMark hR hg d ha j
    let g z := Nested.budget (upsilon N Q T) q F j (Nested.select F d z)
    let L := simplexPrice q j
    have hl := (simplexPrice_pos hq j).le
    obtain ⟨hi,he⟩ := hf.outer_pair hq j d
    have hu (p : ℝ) (hs : p = 2 ∨ p = q) :
        MemLp (L • g) (ENNReal.ofReal p) (upsilon N Q T) := (hi p hs).const_smul _
    have hd (z : JumpDomain N) (hz : z.2 ∈ Set.Ioc a T) :
        markSize μ a (h.combo exchangeMark U d a j) q z ≤ |(L • g) z| := by
      obtain ⟨hv,hw⟩ := ih (Nested.select F d z)
      apply (h.simplex_size exchangeMark hp hR hb hf.meas hr d j z hz hv).trans
      exact hw.trans (le_abs_self _)
    obtain ⟨hv,hw⟩ := controlled_maximal h k hy hY hZ ha le_rfl hq hu hd
    rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,norm_eq_abs,abs_of_nonneg hl,
      ← mul_add] at hw
    refine ⟨hv,hw.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hl)
      (rpow_nonneg (maximalCost_pos hq).le _)).trans_eq ?_)⟩
    rw [← mul_assoc,simplexPrice,simplexPrice,pow_succ']

end Kawasaki.Auxiliary

