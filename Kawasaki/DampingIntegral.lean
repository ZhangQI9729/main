import Kawasaki.BandDamping

/-! Hölder with time exponents 8/7 and 8 for the mode kernel.
The time integral supplies the power b^(-7/8) of the decay rate. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}

variable {f : ℝ → ℝ} {r : ℝ}

def relax (b t r : ℝ) := exp (-b*(t-r))

theorem relax_cont (b t : ℝ) : Continuous (relax b t) := by unfold relax; fun_prop

theorem relax_pos (b t r : ℝ) : 0 < relax b t r := exp_pos _

theorem relax_le (hb : 0 ≤ b) (hr : r ≤ t) : relax b t r ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sub_nonneg.mpr hr))

theorem relax_mono (h : a ≤ b) (hr : r ≤ t) : relax b t r ≤ relax a t r :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sub_nonneg.mpr hr))

theorem relax_int (hb : 0 < b) (ht : 0 ≤ t) : (∫ r in Ioc 0 t, relax b t r) ≤ b⁻¹ := by
  have hd (r : ℝ) : HasDerivAt (fun r => relax b t r / b) (relax b t r) r := by
    convert ((((hasDerivAt_id' r).const_sub t).const_mul (-b)).exp.div_const b) using 1
    unfold relax
    field_simp
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((relax_cont _ _).intervalIntegrable _ _)]
  rw [show relax b t t = 1 by simp [relax],one_div]
  exact sub_le_self _ (div_nonneg (relax_pos _ _ _).le hb.le)

theorem relax_power (hb : 0 < b) (ht : 0 ≤ t) :
    (∫ r in Ioc 0 t, relax b t r ^ ((8:ℝ)/7)) ≤ b⁻¹ := by
  apply le_trans _ (relax_int hb ht)
  have hc := relax_cont b t
  have hi : Continuous (fun r => relax b t r ^ ((8:ℝ)/7)) :=
    hc.rpow_const fun r => Or.inl (relax_pos b t r).ne'
  apply integral_mono_ae ((time_cont_lp hi.continuousOn t).integrable (by norm_num))
    ((time_cont_lp hc.continuousOn t).integrable (by norm_num))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact Real.rpow_le_self_of_le_one (relax_pos _ _ _).le (relax_le hb.le hr.2) (by norm_num)

theorem relax_holder (hb : 0 < b) (ht : 0 ≤ t) (hf : MemLp f 8 (timeLaw t)) (hp : ∀ r, 0 ≤ f r) :
    (∫ r in Ioc 0 t, relax b t r * f r) ≤ (b⁻¹)^((7:ℝ)/8) * eighth f t := by
  have he : Real.HolderConjugate (8/7) 8 := by rw [Real.holderConjugate_iff]; norm_num
  have hi : MemLp (relax b t) (ENNReal.ofReal (8/7)) (timeLaw t) :=
    (time_cont_lp (relax_cont b t).continuousOn t).mono_exponent (by
      simpa using ENNReal.ofReal_le_ofReal (by norm_num : (8:ℝ)/7 ≤ 8))
  have hj : MemLp f (ENNReal.ofReal 8) (timeLaw t) := by simpa using hf
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg he
    (ae_of_all _ fun _ => (relax_pos _ _ _).le) (ae_of_all _ hp) hi hj
  refine hh.trans ?_
  rw [show 1/((8:ℝ)/7) = 7/8 by norm_num,one_div]
  simp only [Real.rpow_ofNat]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (relax_pos _ _ _).le _)
      (relax_power hb ht) (by norm_num)) (eighth_nonneg f t)

end Kawasaki.Comparison

