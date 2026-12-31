import Kawasaki.BracketMoment

/-! l:auxbracket. Uniform in the site, terminal time and smooth cutoff.
The two unsubtracted deterministic terminal values are also identified. -/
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
open scoped ComplexConjugate
variable {ρ : Plane → ℝ} {J : ℝ}

theorem symbol_cutRow (H : Cutoff ρ) (J : ℝ) (x y : Grid N) :
    symbol (cutRow ρ J x) y = cutSymbol ρ J (centered y) * mode y x := by
  let a := cutSymbol ρ J
  have he (k : Grid N) : gridOp a (mode k) x = a (centered k) * mode k x := by
    simp [gridOp,dft_mode]
  have hv : conj (gridOp a (mode (-y)) x) = gridOp a (mode y) x := by
    rw [he,he,centered_neg]
    simp only [a,H.cut_neg,map_mul,Complex.conj_ofReal,mode_neg_left,starRingEnd_self_apply]
  apply Eq.trans _ (he y)
  rw [show gridOp a (mode y) x =
    (gridOp a (mode y) x + conj (gridOp a (mode (-y)) x))/2 by rw [hv]; ring]
  rw [gridOp_conv,gridOp_conv]
  simp only [symbol,cutRow,convGrid,map_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [map_mul,mode_neg_left]
  simp only [starRingEnd_self_apply]
  change ((stencil N a (x-z)).re:ℂ)*mode y z = _
  rw [Complex.re_eq_add_conj]
  ring

theorem Critical.point_prediction (k : Critical K β Q δ m c B D r C)
    (x : Grid N) (T : ℝ) : prediction K Q 1 (pointRow x) T T = C := by
  rw [prediction_end k.invariant k.stable,← k.renorm]
  apply sum_congr rfl
  intro i _
  simp [Chaos.intensity,Chaos.symbol,pointRow,apply_ite Complex.ofReal]

theorem Critical.cut_prediction (k : Critical K β Q δ m c B D r C) (H : Cutoff ρ)
    (J : ℝ) (x : Grid N) (T : ℝ) :
    prediction K Q 1 (cutRow ρ J x) T T = cutVar K Q ρ J := by
  rw [prediction_end k.invariant k.stable]
  apply sum_congr rfl
  intro i hi
  rw [Chaos.intensity,symbol_cutRow H,centered_index (mem_freqBox.mp hi),norm_mul,mode_norm,
    mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def tvCost (H : Cutoff ρ) (D r B c q : ℝ) :=
  bracketFactor D r B c ⌈q⌉₊ * (2*fieldPrice H B)^2

variable (k : Critical K β Q δ m c B D r C)
include h k

theorem auxbracket (H : Cutoff ρ) (hq : 1 ≤ q) (x : Grid N)
    (hu : u = pointRow x ∨ ∃ J : ℝ, 1 ≤ J ∧ u = cutRow ρ J x) (T : ℝ) :
    AllLp μ (bracketTV K β Q 1 δ X u T) ∧
    lpNorm (bracketTV K β Q 1 δ X u T) (ENNReal.ofReal q) μ ≤
      tvCost H D r B c q * δ * width N^7 := by
  have hw := width_one N
  have hj := fieldPrice_ge H k.hB
  have hR : 0 < fieldPrice H B*width N^2 :=
    mul_pos (zero_lt_one.trans_le hj) (pow_pos (zero_lt_one.trans_le hw) _)
  have he : mass u ≤ fieldPrice H B*width N^2 := by
    rcases hu with rfl|⟨J,hJ,rfl⟩
    · rw [mass_point]
      exact one_le_mul_of_one_le_of_one_le hj (one_le_pow₀ hw)
    apply (cut_price H hJ x).trans
    exact mul_le_mul_of_nonneg_right (by unfold fieldPrice; linarith [k.hB]) (sq_nonneg _)
  obtain ⟨hi,hb⟩ := bracket_lp h k hq hR he T
  exact ⟨hi,hb.trans_eq (by unfold tvCost; ring)⟩

end Kawasaki.Auxiliary

