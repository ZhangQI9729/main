import Kawasaki.EnergyChanges

/-! Integral Gronwall estimate with an integrable growth coefficient and
time-dependent damping, retaining the full dissipative integral. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Energy
open JumpSystem Comparison
variable {T s t a b : ℝ} {f g u v F G : ℝ → ℝ}

def accum (f : ℝ → ℝ) (t : ℝ) := ∫ r, f r ∂timeLaw t

theorem accum_zero (f : ℝ → ℝ) : accum f 0 = 0 := by simp [accum,timeLaw]
theorem accum_nonneg (hf : ∀ t, 0 ≤ f t) (t : ℝ) : 0 ≤ accum f t := integral_nonneg hf

theorem accum_le (h : Integrable f (timeLaw T)) (hf : ∀ t, 0 ≤ f t) (ht : t ≤ T) :
    accum f t ≤ accum f T := time_integral_le ht h (ae_of_all _ hf)

theorem Changes.restrict (h : Changes T F f) (ht : t ≤ T) : Changes t F f :=
  ⟨h.int.mono_measure (time_le ht),fun s hs => h.eq s (Icc_subset_Icc_right ht hs)⟩

theorem Changes.gronwall (h : Changes T F f) (ht : 0 ≤ T)
    (hg : Integrable g (timeLaw T)) (hgp : ∀ r, 0 ≤ g r)
    (hu : Integrable u (timeLaw T)) (hup : ∀ r, 0 ≤ u r)
    (hf : ∀ᵐ r ∂timeLaw T, f r ≤ g r*F r+u r) :
    F T ≤ exp (accum g T) * (F 0 + accum u T) := by
  let q := fun t => exp (-accum g t)
  have hq : Changes T q (fun t => q t * (-g t)) := by
    simpa only [neg_one_mul,accum,q] using ((Changes.primitive hg).scale (-1)).exponential ht
  have hh := hq.mul h ht
  have hle : q T * F T ≤ q 0 * F 0 + accum u T := by
    rw [hh.eq T (right_mem_Icc.mpr ht)]
    apply add_le_add le_rfl (integral_mono_ae hh.int hu _)
    filter_upwards [hf] with r hr
    have hp : 0 ≤ q r := (exp_pos _).le
    have hb : q r ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (accum_nonneg hgp _))
    linarith [mul_le_mul_of_nonneg_left hr hp,mul_le_of_le_one_left (hup r) hb]
  simp only [q,accum_zero,inv_one,exp_zero,one_mul,exp_neg] at hle
  exact (inv_mul_le_iff₀ (exp_pos _)).mp hle

variable {k j r : ℝ → ℝ} {B : ℝ}

def tilt (k : ℝ → ℝ) (t : ℝ) := exp (2 * accum k t)

theorem tilt_one (hk : ∀ t, 0 ≤ k t) (t : ℝ) : 1 ≤ tilt k t :=
  one_le_exp_iff.mpr (mul_nonneg (by norm_num) (accum_nonneg hk _))

theorem tilt_le (hi : Integrable k (timeLaw T)) (hk : ∀ t, 0 ≤ k t) (ht : t ≤ T) :
    tilt k t ≤ tilt k T := exp_le_exp.mpr
  (mul_le_mul_of_nonneg_left (accum_le hi hk ht) (by norm_num))

theorem damped (h : Changes T F f) (ht : t ∈ Icc 0 T)
    (hg : Integrable g (timeLaw T)) (hgp : ∀ r, 0 ≤ g r) (hB : accum g T ≤ B)
    (hk : Integrable k (timeLaw T)) (hkp : ∀ r, 0 ≤ k r)
    (hj : Integrable j (timeLaw T)) (hjp : ∀ r, 0 ≤ j r)
    (hr : Integrable r (timeLaw T)) (hrp : ∀ s, 0 ≤ r s) (h₀ : 0 ≤ F 0)
    (hf : ∀ᵐ s ∂timeLaw T, f s + j s ≤ (g s - 2*k s)*F s + r s) :
    tilt k t * F t + accum j t ≤ exp B * (F 0 + tilt k T * accum r T) := by
  have hT := ht.1.trans ht.2
  have hu : Changes T (tilt k) (fun s => tilt k s * (2*k s)) :=
    ((Changes.primitive hk).scale 2).exponential hT
  have hw := (hu.mul h hT).add (Changes.primitive hj)
  have ht0 : tilt k 0 = 1 := by simp [tilt,accum_zero]
  have ht' (s) := zero_le_one.trans (tilt_one hkp s)
  have hz := (hw.restrict ht.2).gronwall ht.1 (hg.mono_measure (time_le ht.2)) hgp
    ((hr.mono_measure (time_le ht.2)).const_mul (tilt k T)) (fun s => mul_nonneg (ht' _) (hrp s))
  have hl : tilt k t * F t + accum j t ≤
      exp (accum g t) * (tilt k 0*F 0 + accum j 0 + accum (fun s => tilt k T*r s) t) := by
    apply hz
    filter_upwards [hf.filter_mono (ae_mono (time_le ht.2)),ae_restrict_mem measurableSet_Ioc] with s hs hm
    change tilt k s*(2*k s)*F s + tilt k s*f s + j s ≤
      g s * (tilt k s * F s + accum j s) + tilt k T*r s
    have he := tilt_le hk hkp (hm.2.trans ht.2)
    linarith [mul_le_mul_of_nonneg_left hs (ht' s),mul_nonneg (hgp s) (accum_nonneg hjp s),
      le_mul_of_one_le_left (hjp s) (tilt_one hkp s),mul_le_mul_of_nonneg_right he (hrp s)]
  rw [ht0,one_mul,accum_zero,add_zero,show accum (fun s => tilt k T*r s) t =
    tilt k T*accum r t from integral_const_mul _ _] at hl
  exact hl.trans (mul_le_mul (exp_le_exp.mpr ((accum_le hg hgp ht.2).trans hB))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (accum_le hr hrp ht.2) (ht' _)))
    (add_nonneg h₀ (mul_nonneg (ht' _) (accum_nonneg hrp _))) (exp_pos _).le)

end Kawasaki.Energy

