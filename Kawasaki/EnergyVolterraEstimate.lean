import Kawasaki.EnergyTimePrimitive

/-! An exponential estimate for integration in the weighted uniform norm. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}

def rescalePath (b : ℝ) (X : Trajectory T) : Trajectory T :=
  ⟨fun t => exp (b*t.val) • X t,by fun_prop⟩

theorem rescale_cancel (b : ℝ) (X : Trajectory T) :
    rescalePath (-b) (rescalePath b X) = X := by
  ext1 t
  simp [rescalePath,smul_smul,← exp_add]

theorem rescale_norm (b : ℝ) (X : Trajectory T) (t : Window T) :
    ‖rescalePath b X t‖ = exp (b*t.val)*‖X t‖ := by
  simp [rescalePath,norm_smul]

theorem rescale_sub (b : ℝ) (X Y : Trajectory T) :
    rescalePath b (X-Y) = rescalePath b X - rescalePath b Y :=
  ContinuousMap.ext fun _ => smul_sub _ _ _

theorem exp_int_upper (hb : 0 < B) (ht : 0 ≤ t) :
    (∫ s, exp (B*s) ∂timeLaw t) ≤ exp (B*t) / B := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun s => exp (B*s)/B) (f' := fun s => exp (B*s))
    (fun s _ => by
      simpa [mul_div_cancel_right₀ _ hb.ne'] using
        (((hasDerivAt_id' s).const_mul B).exp.div_const B))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_of_le ht] at he
  exact he.trans_le (sub_le_self _ (by positivity))

theorem weighted_primitive (ht : 0 ≤ T) (hK : 0 ≤ K) (hb : 0 < B) (hk : K ≤ B/2)
    (h : ∀ t, ‖X t‖ ≤ K*exp (B*t.val)*‖Y‖) :
    ‖rescalePath (-B) (timePrimitive ht X)‖ ≤ (1/2)*‖Y‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hi : Integrable (unfoldPath ht X) (timeLaw t) :=
    (unfold_cont ht X).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi' : Integrable (fun s => exp (B*s)) (timeLaw t) :=
    (show Continuous (fun s => exp (B*s)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hu : ‖timePrimitive ht X t‖ ≤ K * (exp (B*t.val)/B)*‖Y‖ := by
    rw [timePrimitive_apply]
    refine (norm_integral_le_integral_norm _).trans ?_
    have he : (∫ s, ‖unfoldPath ht X s‖ ∂timeLaw t) ≤
        ∫ s, K * exp (B*s) * ‖Y‖ ∂timeLaw t := by
      apply integral_mono_ae hi.norm ((hi'.const_mul K).mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      let u : Window T := ⟨s,hs.1.le,hs.2.trans t.property.2⟩
      change ‖unfoldPath ht X u‖ ≤ _
      rw [unfold_eq]
      exact h u
    rw [integral_mul_const,integral_const_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_int_upper hb t.property.1) hK) (norm_nonneg _))
  rw [rescale_norm,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine hu.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ exp (B*t.val)/B)) (norm_nonneg _)).trans ?_)
  exact le_of_eq (by field_simp)

end Kawasaki.Energy

