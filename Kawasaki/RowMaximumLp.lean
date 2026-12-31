import Kawasaki.ErrorHermite
import Kawasaki.GridLpNorm

/-! The finite-site maximal estimate for arbitrary real moments, with the factor n^(1/q). -/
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

variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [IsProbabilityMeasure μ] in
theorem lp_pi_cap {F : ι → Ω → ℝ} (hq : 0 < q)
    (hi : ∀ i, MemLp (F i) (ENNReal.ofReal q) μ ∧ lpNorm (F i) (ENNReal.ofReal q) μ ≤ C) :
    MemLp (fun w i => F i w) (ENNReal.ofReal q) μ ∧
    lpNorm (fun w i => F i w) (ENNReal.ofReal q) μ ≤ (Fintype.card ι:ℝ)^q⁻¹ * C := by
  have hc : 0 ≤ C := lpNorm_nonneg.trans (hi (Classical.arbitrary ι)).2
  let f (w : Ω) (i : ι) := F i w
  have hm : AEStronglyMeasurable f μ := (aemeasurable_pi_lambda _ fun i =>
    (hi i).1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hg (i : ι) (_ : i ∈ univ) : Integrable (fun w => ‖F i w‖ ^ q) μ := by
    simpa only [ENNReal.toReal_ofReal hq.le] using
      (hi i).1.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have he (w : Ω) : ‖f w‖^q ≤ ∑ i, ‖F i w‖^q := by
    obtain ⟨i,hi',hm'⟩ := univ.exists_max_image (fun i => ‖F i w‖) univ_nonempty
    refine le_trans ?_ (single_le_sum (f := fun i => ‖F i w‖^q) (fun _ _ => by positivity) hi')
    exact rpow_le_rpow (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun j => hm' j (mem_univ j)) hq.le
  have hf : Integrable (fun w => ‖f w‖^q) μ := by
    refine (integrable_finset_sum _ hg).mono'
      (hm.norm.aemeasurable.pow_const q).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_of_nonneg (by positivity : 0 ≤ ‖f w‖^q)]
    exact he w
  constructor
  · apply (integrable_norm_rpow_iff hm (by positivity : ENNReal.ofReal q ≠ 0)
      ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hq.le] using hf
  have hb : (∫ w, ‖f w‖^q ∂μ) ≤ (Fintype.card ι:ℝ) * C^q := by
    apply (integral_mono hf (integrable_finset_sum _ hg) he).trans
    rw [integral_finset_sum _ hg]
    refine le_trans (b := ∑ _i : ι, C^q) (sum_le_sum fun i _ => ?_) (by simp)
    have hl := rpow_le_rpow lpNorm_nonneg (hi i).2 hq.le
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness)
      (hi i).1.aestronglyMeasurable,ENNReal.toReal_ofReal hq.le,
      rpow_inv_rpow (integral_nonneg fun _ => by positivity) hq.ne'] at hl
    exact hl
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness) hm,
    ENNReal.toReal_ofReal hq.le]
  apply (rpow_le_rpow (integral_nonneg fun _ => by positivity) hb (by positivity : 0 ≤ q⁻¹)).trans_eq
  rw [mul_rpow (by positivity) (by positivity), rpow_rpow_inv hc hq.ne']

theorem lp_downgrade {f : Ω → ℝ} {l : ℝ} (hl : l ≤ q)
    (hi : MemLp f (ENNReal.ofReal q) μ) (hb : lpNorm f (ENNReal.ofReal q) μ ≤ C) :
    MemLp f (ENNReal.ofReal l) μ ∧ lpNorm f (ENNReal.ofReal l) μ ≤ C := by
  have he := ENNReal.ofReal_le_ofReal hl
  refine ⟨hi.mono_exponent he,le_trans ?_ hb⟩
  rw [← toReal_eLpNorm hi.aestronglyMeasurable,← toReal_eLpNorm hi.aestronglyMeasurable]
  exact ENNReal.toReal_mono hi.2.ne (eLpNorm_le_eLpNorm_of_exponent_le he hi.aestronglyMeasurable)

end Kawasaki.Auxiliary

