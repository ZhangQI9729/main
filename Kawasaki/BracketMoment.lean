import Kawasaki.BracketPrimitive
import Kawasaki.WeightedBound

/-! A one-time rough moment controls the bracket defect integrated over
the infinite past. The time weight is deterministic. -/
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

def spinSize (K : Kac (Grid N)) (δ : ℝ) (σ : Config (Grid N)) :=
  rough K δ (σ,0)^2

theorem spinSize_pos (K : Kac (Grid N)) (δ : ℝ) (σ : Config (Grid N)) :
    0 ≤ spinSize K δ σ := sq_nonneg _

theorem spinSize_le (K : Kac (Grid N)) (δ : ℝ) (w : State N) :
    spinSize K δ w.1 ≤ rough K δ w^2 := by
  have he : noise K δ (w.1,0) = w.2 + noise K δ w := by
    funext x
    simp [noise,fluct]
  apply pow_le_pow_left₀ (zero_le_one.trans (rough_one _ _ _))
  unfold rough
  simp only [he,norm_zero,add_zero]
  linarith [norm_add_le w.2 (noise K δ w)]

variable (k : Critical K β Q δ m c B D r C)
include h k

theorem spinSize_moment (t : ℝ) (p : ℕ) :
    (∫ w, spinSize K δ (X t w) ^ p ∂μ) ≤ roughCost D r B (2*p)*width N^(2*p) := by
  have hy := driven h k.invariant k.stable (k.sector.trans_lt (by norm_num)) δ
  let F (w : Ω) := (X t w,remainder K β 1 Q δ X t w)
  have hf : Measurable F := hy.pair t
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
  have hs : Rough K β Q δ m B D r (μ.map F) := by
    unfold F; rw [hy.stationary]; exact k.rough_law h
  have hm : Continuous (fun w : State N => spinSize K δ w.1 ^ p) :=
    ((continuous_of_discreteTopology (f := spinSize K δ)).comp continuous_fst).pow _
  rw [← integral_map hf.aemeasurable hm.aestronglyMeasurable]
  refine (integral_mono (hs.int hm) (hs.int ((cont_rough K δ).pow (2*p))) ?_).trans
    (hs.estimate _)
  intro w
  simp only [pow_mul]
  exact pow_le_pow_left₀ (spinSize_pos _ _ _) (spinSize_le _ _ _) p

def brWeight (K : Kac (Grid N)) (Q δ B : ℝ) (u : Grid N → ℝ) (T s : ℝ) :=
  bracketCost B*δ*rowWeight K (backward K Q 1 u T s)

omit h in
theorem brWeight_pos (u : Grid N → ℝ) (T s : ℝ) : 0 ≤ brWeight K Q δ B u T s :=
  mul_nonneg (mul_pos (bracketCost_pos k.hB) k.hd).le (weight_nonneg _ _)

theorem tv_dom (u : Grid N → ℝ) (T : ℝ) :
    ∀ᵐ w ∂μ, ‖bracketTV K β Q 1 δ X u T w‖ ≤
      ∫ s in Set.Iic T, brWeight K Q δ B u T s * spinSize K δ (X s w) := by
  have hM := mass_pos u
  have hi := (k.backward_weight (show 0 < mass u + 1 by positivity)
    (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num) (a := mass u)) T).1
  obtain ⟨L,hL⟩ := (Set.finite_range (spinSize K δ)).bddAbove
  filter_upwards [Kac.stationary_sector (k := K) (β := β) h (fun _ => rfl) hm hp] with w hw
  have hg := bracket_integrable h k.toScale u T w
  have hj := (backward_variance k.invariant k.stable u T).1
  have he := cumul_variation (hg.sub hj)
  rw [cumul_sub hg hj] at he
  have hne := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] at hne
  rw [Real.norm_of_nonneg (show 0 ≤ bracketTV K β Q 1 δ X u T w from ENNReal.toReal_nonneg)]
  refine hne.trans (integral_mono (hg.sub hj).abs
    ((hi.const_mul (bracketCost B*δ)).mul_bdd (h.time_measurable w (spinSize K δ)).aestronglyMeasurable
      (c := L) (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (spinSize_pos _ _ _)]
                                        exact hL (Set.mem_range_self _))) ?_)
  exact fun t => k.bracket_defect (w := (X t w,0)) (hw t).1
    (advance_center K Q 1 (centerVec u) (T-t))

def bracketFactor (D r B c : ℝ) (p : ℕ) := bracketCost B*potentialCost c B*
  roughCost D r B (2*p) ^ ((p:ℝ)⁻¹)

omit h in
theorem bracketFactor_pos (p : ℕ) : 0 < bracketFactor D r B c p :=
  mul_pos (mul_pos (bracketCost_pos k.hB) (potentialCost_pos k.pos k.hB))
    (rpow_pos_of_pos (roughCost_pos k.hD k.hB _ _) _)

theorem bracket_lp (hq : 1 ≤ q) (hR : 0 < R) (hu : mass u ≤ R) (T : ℝ) :
    AllLp μ (bracketTV K β Q 1 δ X u T) ∧
    lpNorm (bracketTV K β Q 1 δ X u T) (ENNReal.ofReal q) μ ≤
      bracketFactor D r B c ⌈q⌉₊ * δ * (2*R)^2 * width N^3 := by
  let p := ⌈q⌉₊
  have hr := zero_lt_one.trans_le hq
  have hp : 0 < p := Nat.ceil_pos.mpr hr
  obtain ⟨L,hL⟩ := (Set.finite_range (spinSize K δ)).bddAbove
  obtain ⟨hi,hv⟩ := k.backward_weight hR hu T
  have hw := zero_lt_one.trans_le (width_one N)
  have hc := mul_pos (bracketCost_pos k.hB) k.hd
  have hd := roughCost_pos k.hD k.hB r (2*p)
  have hU := mul_pos hc (mul_pos (by positivity : 0 < (2*R)^2)
    (mul_pos (potentialCost_pos k.pos k.hB) hw))
  have he := weighted_bound (μ := μ) (W := brWeight K Q δ B u T)
    (F := fun w t => spinSize K δ (X t w)) (hi.const_mul _) (brWeight_pos k u T)
    hU (by rw [show brWeight K Q δ B u T = fun s => bracketCost B * δ *
        rowWeight K (backward K Q 1 u T s) by rfl,integral_const_mul]
           exact mul_le_mul_of_nonneg_left hv hc.le)
    (h.joint (spinSize K δ)) (fun _ _ => spinSize_pos _ _ _)
    (fun _ _ => hL (Set.mem_range_self _))
    (by positivity : 0 ≤ roughCost D r B (2*p)^((p:ℝ)⁻¹) * width N^2)
    (p := p) (fun t => by
      rw [mul_pow,rpow_inv_natCast_pow hd.le hp.ne',← pow_mul]; exact spinSize_moment h k t p)
    (bracketTV_measurable h k.toScale u T) (tv_dom h k u T) hr (Nat.le_ceil q)
  refine ⟨he.1,he.2.trans_eq ?_⟩
  unfold bracketFactor p
  ring

end Kawasaki.Auxiliary
