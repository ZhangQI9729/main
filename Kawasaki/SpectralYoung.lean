import Kawasaki.SpectralHolder

/-! Counting norms of nonnegative functions indexed by the reciprocal exponent. Young's inequality with constant one. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Chaos
variable {G : Type} [Fintype G] {u v w : G → ℝ} {a b c : ℝ}

def countNorm (a : ℝ) (u : G → ℝ) := (∑ i, u i ^ a⁻¹) ^ a

theorem countNorm_nonneg (hu : ∀ i, 0 ≤ u i) (a : ℝ) : 0 ≤ countNorm a u :=
  rpow_nonneg (sum_nonneg fun i _ => rpow_nonneg (hu i) _) _

theorem countNorm_bound (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (ha : 0 < a)
    {D : ℝ} (hd : 0 ≤ D) (he : ∀ i, u i ≤ v i ^ a * D) :
    countNorm a u ≤ (∑ i, v i) ^ a * D := by
  have h (i : G) : u i ^ a⁻¹ ≤ v i * D ^ a⁻¹ := by
    apply (rpow_le_rpow (hu i) (he i) (by positivity : 0 ≤ a⁻¹)).trans_eq
    rw [mul_rpow (rpow_nonneg (hv i) _) hd,rpow_rpow_inv (hv i) ha.ne']
  unfold countNorm
  refine (rpow_le_rpow (sum_nonneg fun i _ => rpow_nonneg (hu i) _)
    (sum_le_sum fun i _ => h i) ha.le).trans_eq ?_
  rw [← sum_mul,mul_rpow (sum_nonneg fun i _ => hv i) (rpow_nonneg hd _),
    rpow_inv_rpow hd ha.ne']

theorem young_product (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hc : 0 < c)
    (hca : c ≤ a) (hcb : c ≤ b) (he : a+b = 1+c) :
    ∑ i, u i * v i ≤ (∑ i, u i ^ a⁻¹ * v i ^ b⁻¹) ^ c *
      ((∑ i, u i ^ a⁻¹) ^ (a-c) * (∑ i, v i ^ b⁻¹) ^ (b-c)) := by
  have hp i := rpow_nonneg (hu i) a⁻¹
  have hq i := rpow_nonneg (hv i) b⁻¹
  have hh := holder_three (fun i => mul_nonneg (hp i) (hq i)) hp hq hc.le
    (sub_nonneg.mpr hca) (sub_nonneg.mpr hcb) (by linarith)
  rw [← mul_assoc]
  refine le_trans (sum_le_sum fun i _ => le_of_eq ?_) hh
  rw [mul_rpow (hp i) (hq i),mul_right_comm ((u i ^ a⁻¹)^c),
    ← rpow_add_of_nonneg (hp i) hc.le (sub_nonneg.mpr hca),mul_assoc,
    ← rpow_add_of_nonneg (hq i) hc.le (sub_nonneg.mpr hcb),
    add_sub_cancel,add_sub_cancel,rpow_inv_rpow (hu i) (hc.trans_le hca).ne',
    rpow_inv_rpow (hv i) (hc.trans_le hcb).ne']

variable [AddCommGroup G]

def freqConv (u v : G → ℝ) (x : G) := ∑ k, u k * v (x-k)

theorem freqConv_nonneg (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (x : G) :
    0 ≤ freqConv u v x := sum_nonneg fun i _ => mul_nonneg (hu i) (hv _)

theorem freqConv_mass (u v : G → ℝ) :
    ∑ x, freqConv u v x = (∑ i, u i)*(∑ i, v i) := by
  unfold freqConv
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun k _ => by
    rw [← mul_sum,show (∑ x, v (x-k)) = ∑ x, v x from (Equiv.subRight k).sum_comp v]

theorem count_young (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hc : 0 < c)
    (hca : c ≤ a) (hcb : c ≤ b) (he : a+b = 1+c) :
    countNorm c (freqConv u v) ≤ countNorm a u * countNorm b v := by
  have hp i := rpow_nonneg (hu i) a⁻¹
  have hq i := rpow_nonneg (hv i) b⁻¹
  have hU := sum_nonneg (s := univ) fun i _ => hp i
  have hV := sum_nonneg (s := univ) fun i _ => hq i
  refine (countNorm_bound (freqConv_nonneg hu hv) (freqConv_nonneg hp hq) hc
    (mul_nonneg (rpow_nonneg hU (a-c)) (rpow_nonneg hV (b-c))) ?_).trans_eq ?_
  · intro x
    have h := young_product hu (fun k => hv (x-k)) hc hca hcb he
    rw [show (∑ k, v (x-k) ^ b⁻¹) = ∑ i, v i ^ b⁻¹ from
      (Equiv.subLeft x).sum_comp (fun i => v i ^ b⁻¹)] at h
    exact h
  rw [freqConv_mass,mul_rpow hU hV,mul_mul_mul_comm,
    ← rpow_add_of_nonneg hU hc.le (sub_nonneg.mpr hca),
    ← rpow_add_of_nonneg hV hc.le (sub_nonneg.mpr hcb),add_sub_cancel,add_sub_cancel]
  rfl

end Kawasaki.Chaos

