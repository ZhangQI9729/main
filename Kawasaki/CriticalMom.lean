import Kawasaki.RoughMoments

/-! l:criticalmom. Uniform in deterministic time, all real p≥1. -/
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
variable {B D r : ℝ}

def roughConstant (D r B p : ℝ) := roughCost D r B ⌈p⌉₊ ^ ((⌈p⌉₊:ℝ)⁻¹)

theorem roughConstant_pos (hD : 0 < D) (hB : 0 < B) (r p : ℝ) : 0 < roughConstant D r B p :=
  rpow_pos_of_pos (roughCost_pos hD hB _ _) _

theorem Critical.moments (a : Critical K β Q δ m c B D r C)
    (h : Chain (K.auxStationary β hQ m hm hp) μ X) (t : ℝ) {p : ℝ} (hp : 1 ≤ p)
    {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {G : State N → E} (hg : Continuous G) (hb : ∀ w, ‖G w‖ ≤ rough K δ w) :
    lpNorm (fun w => G (X t w,remainder K β 1 Q δ X t w)) (ENNReal.ofReal p) μ ≤
      roughConstant D r B p * width N := by
  let Y := remainder K β 1 Q δ X
  have hy : Driven h Y (velocity K β 1 Q δ) :=
    driven h a.invariant a.stable (by linarith [a.sector]) δ
  let F (w : Ω) := (X t w,Y t w)
  have hf : Measurable F := hy.pair t
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
  have hs : Rough K β Q δ m B D r (μ.map F) := by
    unfold F; rw [hy.stationary]; exact a.rough_law h
  have hl := hs.allLp hg
  have he : AllLp μ (fun w => G (F w)) := fun j hj =>
    (hl j hj).comp_measurePreserving ⟨hf,rfl⟩
  have hr := zero_lt_one.trans_le hp
  apply lower_lp he (mul_nonneg (roughConstant_pos a.hD a.hB r p).le
    (zero_le_one.trans (width_one N))) hr (Nat.le_ceil p)
  have hc : Continuous (fun w => ‖G w‖^⌈p⌉₊) := hg.norm.pow _
  rw [← integral_map hf.aemeasurable hc.aestronglyMeasurable,mul_pow,roughConstant,
    rpow_inv_natCast_pow (roughCost_pos a.hD a.hB r _).le (Nat.ceil_pos.mpr hr).ne']
  exact (integral_mono (hs.int hc) (hs.int ((cont_rough K δ).pow _))
    (fun w => pow_le_pow_left₀ (norm_nonneg _) (hb w) _)).trans (hs.estimate _)

theorem Critical.criticalmom (a : Critical K β Q δ m c B D r C)
    (h : Chain (K.auxStationary β hQ m hm hp) μ X) (t : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    lpNorm (remainder K β 1 Q δ X t) (ENNReal.ofReal p) μ +
    lpNorm (fun w => K.rescaled δ (X t w)) (ENNReal.ofReal p) μ ≤
      2*roughConstant D r B p * width N := by
  rw [mul_assoc,two_mul (roughConstant D r B p * width N)]
  apply add_le_add
  · exact a.moments h t hp continuous_snd (fun w => by
      unfold rough; linarith [norm_nonneg (noise K δ w),norm_nonneg (K.rescaled δ w.1)])
  · exact a.moments h t hp
      ((continuous_of_discreteTopology (f := K.rescaled δ)).comp continuous_fst)
      (fun w => by simp only [rough,Function.comp_apply]
                   linarith [norm_nonneg w.2,norm_nonneg (noise K δ w)])

end Kawasaki.Auxiliary
