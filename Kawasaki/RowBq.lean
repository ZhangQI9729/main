import Kawasaki.RowControl

/-! Interpolation of the row bound for every real q ≥ 2, equation (bq). -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}

theorem square_interpolate {A : Type} [MeasurableSpace A] {ν : Measure A} {f : A → ℝ}
    {q : ℝ} (hq : 2 ≤ q) (hR : 0 ≤ R) (hm : Measurable f) (hb : ∀ x, |f x| ≤ R)
    (hi : Integrable (fun x => f x ^ 2) ν) :
    MemLp f (ENNReal.ofReal q) ν ∧
    lpNorm f (ENNReal.ofReal q) ν ≤ R^(1-2/q)*(∫ x, f x ^ 2 ∂ν)^q⁻¹ := by
  have hp : 0 < q := by linarith
  have he (x : A) : |f x|^q ≤ R^(q-2)*f x^2 := by
    have hi' := rpow_le_rpow (abs_nonneg _) (hb x) (sub_nonneg.mpr hq)
    apply le_trans _ (mul_le_mul_of_nonneg_right hi' (sq_nonneg (f x)))
    rw [← sq_abs (f x), ← rpow_two,← rpow_add' (abs_nonneg _) (by linarith),
      sub_add_cancel]
  have hl := hi.const_mul (R^(q-2))
  have hg : Integrable (fun x => |f x| ^ q) ν := by
    refine hl.mono' (hm.abs.pow_const q).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |f x|^q)]
    exact he x
  constructor
  · apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hp.le,norm_eq_abs] using hg
  rw [← size_eq_lp hp hm.aestronglyMeasurable,pSize]
  apply (rpow_le_rpow (integral_nonneg fun x => by positivity)
    (integral_mono hg hl he) (inv_nonneg.mpr hp.le)).trans_eq
  rw [integral_const_mul,mul_rpow (by positivity) (integral_nonneg fun _ => sq_nonneg _),
    ← rpow_mul hR,show (q-2)*q⁻¹ = 1-2/q by field_simp]

def rowPrice (B q : ℝ) := (4*B)^(1-2/q)*(4/auxFloor*B)^q⁻¹

theorem rowPrice_pos (hb : 0 < B) (q : ℝ) : 0 < rowPrice B q := by
  have := auxFloor_pos
  unfold rowPrice
  positivity

variable (k : Scale K β θ Q δ m c B)
include k

theorem Scale.bq {q : ℝ} (hq : 2 ≤ q) (hu : centerVec u ∈ bandBox N) (T : ℝ) :
    let f := siteJump K Q θ δ u T
    (∀ d, |f d| ≤ 4*(B*δ)) ∧
    (∫ d, f d^2 ∂upsilon N Q T) = 4/auxFloor*prediction K Q θ u T T ∧
    MemLp f (ENNReal.ofReal q) (upsilon N Q T) ∧
    lpNorm f (ENNReal.ofReal q) (upsilon N Q T) ≤
      rowPrice B q * δ^(1-2/q) * (width N)^q⁻¹ := by
  intro f
  have hd := k.hd
  have hb := k.hB
  have ha := auxFloor_pos
  have hw := width_one N
  have hp : 0 < q := by linarith
  have he (d) : |f d| ≤ 4*(B*δ) := k.row_amplitude Unit hu T _ () _
  obtain ⟨hi,hs⟩ := k.site_square u T
  obtain ⟨hg,hl⟩ := square_interpolate hq (by positivity : 0 ≤ 4*(B*δ))
    (site_jump_measurable k.invariant _ _ _ _ _) he hi
  refine ⟨he,hs,hg,hl.trans ?_⟩
  have hv := hs.le.trans (mul_le_mul_of_nonneg_left (k.row_variance hu T)
    (by positivity : 0 ≤ 4/auxFloor))
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _)
    hv (inv_nonneg.mpr hp.le)) (by positivity)).trans_eq
  rw [← mul_assoc,← mul_assoc (4/auxFloor),mul_rpow (by positivity) hd.le,
    mul_rpow (by positivity) (zero_le_one.trans hw),rowPrice]
  ring

end Kawasaki.Auxiliary

