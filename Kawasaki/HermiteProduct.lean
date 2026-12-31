import Kawasaki.HermiteEnvelope

/-! Product moment estimate for the simultaneous second and third Hermite correction. -/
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

omit h in
theorem qvCost_nonneg (H : Cutoff ρ) (hq : 2 ≤ q) : 0 ≤ qvCost H D r B c q := by
  have hn := noiseMaxPrice_pos k.hB hq
  have hb := k.hB
  have hg := bracketFactor_pos k ⌈q⌉₊
  unfold qvCost tvCost
  positivity

theorem cap_bound (H : Cutoff ρ) (hq : 2 ≤ q) (x : Grid N)
    (hu : u = pointRow x ∨ ∃ J : ℝ, 1 ≤ J ∧ u = cutRow ρ J x) (T : ℝ) :
    let U := pastPeak (terminalM K β Q 1 δ X u T) T
    let E := pastPeak (qvError h 1 δ u T) T
    let Z := correctionCap B δ (width N) U E
    MemLp Z (ENNReal.ofReal q) μ ∧
    lpNorm Z (ENNReal.ofReal q) μ ≤ hermiteCost H D r B c q * δ * width N^8 := by
  intro U E Z
  have h2 : 2 ≤ 2*q := by linarith
  have hp : 0 < q := by linarith
  have hp' := ENNReal.one_le_ofReal.mpr (show 1 ≤ q by linarith)
  have hw := width_one N
  have hw' : 0 < width N := by linarith
  have hb := k.hB
  have hd := k.hd
  have hn := noiseMaxPrice_pos hb h2
  have hqv := qvCost_nonneg k H hq
  have hqv' := qvCost_nonneg k H h2
  obtain ⟨_,hi,hl⟩ := terminal_peak h k.toScale (terminal_band H x hu) h2 T
  obtain ⟨_,hj,hm⟩ := Dbound h k H h2 x hu T
  obtain ⟨_,he,hf⟩ := Dbound h k H hq x hu T
  haveI := twice_holder q
  obtain ⟨hg,hh⟩ := held_prod (b := ENNReal.ofReal q) hi hj
  have hU := hl.trans (mul_le_mul_of_nonneg_left (sqrt_width N) hn.le)
  have hx := hh.trans (mul_le_mul hU hm lpNorm_nonneg (by positivity))
  have hV : MemLp (fun _ : Ω => B*width N) (ENNReal.ofReal q) μ := memLp_const _
  have hV' : lpNorm ((fun _ : Ω => B*width N) + E) (ENNReal.ofReal q) μ ≤
      (B+qvCost H D r B c q)*width N^8 := by
    apply (lpNorm_add_le hV hp').trans
    rw [fixed_lp μ _ hp,abs_of_nonneg (by positivity : 0 ≤ B*width N),add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (le_self_pow₀ hw (by decide)) hb.le)
      (hf.trans ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hqv
    exact (mul_le_of_le_one_left (by positivity) k.unit).trans
      (pow_le_pow_right₀ hw (by decide))
  have h3 := hg.const_smul (3:ℝ)
  have h8 := (hV.add he).const_smul (8*(B*δ))
  refine ⟨he.add (h3.add h8),?_⟩
  unfold Z correctionCap
  apply (lpNorm_add_le he hp').trans
  apply (add_le_add hf (lpNorm_add_le h3 hp')).trans
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,coe_nnnorm,norm_eq_abs,norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by positivity : 0 < 8*(B*δ))]
  have hva := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide : 7 ≤ 8))
    (mul_nonneg hqv hd.le)
  apply (add_le_add hva (add_le_add
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left hV' (by positivity : 0 ≤ 8*(B*δ))))).trans_eq
  unfold hermiteCost
  ring

end Kawasaki.Auxiliary

