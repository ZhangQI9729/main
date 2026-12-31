import Kawasaki.PastMixed

/-! Maximal inequalities for the actual linear and squared marks, uniform in the starting time. -/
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

def noiseMaxPrice (B q : ℝ) :=
  (maximalCost q)^q⁻¹ * (rowPrice B 2 + rowPrice B q)

theorem noiseMaxPrice_pos (hb : 0 < B) (hq : 2 ≤ q) : 0 < noiseMaxPrice B q :=
  mul_pos (rpow_pos_of_pos (maximalCost_pos hq) _)
    (add_pos (rowPrice_pos hb _) (rowPrice_pos hb _))

variable (k : Scale K β θ Q δ m c B)
include h k

theorem controlled_maximal {F : Marked Ω (Grid N × Grid N)} (hm : PredictableMark h.past a F)
    {Z : Ω → ℝ} (hi : AllLp μ Z) (hz : ∀ w, ∀ t ∈ Set.Ioc a b, ∀ i, |F t w i| ≤ Z w)
    (hab : a ≤ b) (ht : b ≤ T) (hq : 2 ≤ q) {g : JumpDomain N → ℝ}
    (hg : ∀ p : ℝ, p = 2 ∨ p = q → MemLp g (ENNReal.ofReal p) (upsilon N Q T))
    (hb : ∀ d : JumpDomain N, d.2 ∈ Set.Ioc a b → markSize μ a F q d ≤ |g d|) :
    let Y := peak (h.compensated exchangeMark F a) a b
    MemLp Y (ENNReal.ofReal q) μ ∧
    lpNorm Y (ENNReal.ofReal q) μ ≤ (maximalCost q)^q⁻¹ *
      (lpNorm g (ENNReal.ofReal 2) (upsilon N Q T) +
        lpNorm g (ENNReal.ofReal q) (upsilon N Q T)) := by
  intro Y
  have hp : 0 < q := by linarith
  obtain ⟨he,hl⟩ := Kac.aux_bdg h k.temp k.sector hm hab hq k.hQ
    (markLp_of_envelope hm hp (hi _ ENNReal.ofReal_ne_top) hz _)
  rw [size_eq_lp hp he.aestronglyMeasurable] at hl
  exact ⟨he,hl.trans (mul_le_mul_of_nonneg_left (past_mixed ht hq hg hb)
    (rpow_nonneg (maximalCost_pos hq).le _))⟩

theorem row_maximal (hq : 2 ≤ q) (hu : centerVec u ∈ bandBox N) (ha : a ≤ T) (j : ℕ) :
    let F := jumpPower (rowMark Ω K Q θ δ u T) (j+1)
    let Y := peak (h.compensated exchangeMark F a) a T
    MemLp Y (ENNReal.ofReal q) μ ∧
    lpNorm Y (ENNReal.ofReal q) μ ≤
      (4*(B*δ))^j * (noiseMaxPrice B q * √(width N)) := by
  intro F Y
  let R := 4*(B*δ)
  let f := siteJump K Q θ δ u T
  have hp : 0 < q := by linarith
  have hd := k.hd
  have hc := k.hB
  have hr : 0 ≤ R := by unfold R; positivity
  have hm : PredictableMark h.past a F := fun i =>
    (row_pred k.invariant h.past Q θ δ u T a i).comp (continuous_id.pow (j+1)).measurable
  have he : MarkBound F (R^(j+1)) := by
    intro t w i
    rw [show F t w i = (rowMark Ω K Q θ δ u T t w i)^(j+1) by rfl,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (k.row_amplitude Ω hu T _ _ _) _
  have hg (p : ℝ) (hs : p = 2 ∨ p = q) :
      MemLp (R^j • f) (ENNReal.ofReal p) (upsilon N Q T) :=
    (k.bq (show 2 ≤ p by rcases hs with rfl|rfl <;> linarith)
      hu T).2.2.1.const_smul _
  have hb (d : JumpDomain N) (ht : d.2 ∈ Set.Ioc a T) :
      markSize μ a F q d ≤ |(R^j • f) d| := by
    have hc' (w : Ω) : markValue a F w d = f d^(j+1) := by
      rw [markValue,max_eq_right ht.1.le]; rfl
    change (∫ w, |markValue a F w d|^q ∂μ)^q⁻¹ ≤ _
    simp only [hc',integral_const,probReal_univ,one_smul,rpow_rpow_inv (abs_nonneg _) hp.ne']
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_pow,abs_of_nonneg hr,pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      ((k.bq hq hu T).1 d) _) (abs_nonneg _)
  obtain ⟨hi,hl⟩ := controlled_maximal h k hm (AllLp.const (R^(j+1)))
    (fun w t _ i => he t w i) ha le_rfl hq hg hb
  have hw := width_one N
  have hv (p : ℝ) (hs : 2 ≤ p) :
      lpNorm (R^j • f) (ENNReal.ofReal p) (upsilon N Q T) ≤
      R^j * (rowPrice B p * √(width N)) := by
    rw [lpNorm_const_smul,coe_nnnorm,norm_eq_abs,abs_of_nonneg (pow_nonneg hr _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
    apply (k.bq hs hu T).2.2.2.trans
    have hd' := rpow_le_one hd.le k.unit (sub_nonneg.mpr
      (div_le_one_of_le₀ hs (by linarith)))
    rw [sqrt_eq_rpow]
    exact mul_le_mul (mul_le_of_le_one_right (rowPrice_pos hc p).le hd')
      (rpow_le_rpow_of_exponent_le hw (by rw [one_div]; exact inv_anti₀ (by norm_num) hs))
      (rpow_nonneg (zero_le_one.trans hw) _) (rowPrice_pos hc p).le
  refine ⟨hi,hl.trans ((mul_le_mul_of_nonneg_left (add_le_add (hv 2 le_rfl) (hv q hq))
    (rpow_nonneg (maximalCost_pos hq).le _)).trans_eq ?_)⟩
  unfold R noiseMaxPrice
  ring

end Kawasaki.Auxiliary

