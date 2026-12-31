import Kawasaki.ConvolutionRecent

/-! The improper stochastic integral converges in the genuine L²(P; H⁻ˢ) norm as the lower endpoint tends to minus infinity. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate
variable {V : Ω → ℝ → RealMode → ℝ} {Y : ℝ → Ω → FourierL2} {u : ℝ} {k : Frequency}

omit [IsProbabilityMeasure P] in
theorem norm_toLp {f : Ω → FourierL2} (h : MemLp f 2 P) :
    ‖h.toLp f‖^2 = ∫ w, ‖f w‖^2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with w hw
  rw [hw,real_inner_self_eq_norm_sq]

def Spatial.integral (h : Spatial P V s Y) (t : ℝ) : Lp FourierL2 2 P :=
  (h.lp t 2 (by norm_num)).toLp (Y t)

def Spatial.truncated (h : Spatial P V s Y) (hν : 0 < ν) (u t : ℝ) : Lp FourierL2 2 P :=
  (h.finite_lp hν u t 2 (by norm_num)).toLp _

omit [IsProbabilityMeasure P] in
theorem Spatial.error (h : Spatial P V s Y) (hν : 0 < ν) (u t : ℝ) :
    dist (h.truncated hν u t) (h.integral t) ≤ exp (-(gap ν * max (t-u) 0))*‖h.integral 0‖ := by
  have he : ‖h.integral u‖ = ‖h.integral 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Spatial.integral,Spatial.integral,norm_toLp,norm_toLp,h.second]
  rw [← he,dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (h.truncated hν u t) (h.integral t),
    (h.finite_lp hν u t 2 (by norm_num)).coeFn_toLp,(h.lp t 2 (by norm_num)).coeFn_toLp,
    (h.lp u 2 (by norm_num)).coeFn_toLp] with w hw hv ht hu
  rw [hw,Pi.sub_apply,Spatial.integral,Spatial.integral,Spatial.truncated,hv,ht,hu,
    finiteField,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact tail_norm hν (t-u) _

omit [IsProbabilityMeasure P] in
theorem Spatial.convergence (h : Spatial P V s Y) (hν : 0 < ν) (t : ℝ) :
    Tendsto (fun u => h.truncated hν u t) atBot (𝓝 (h.integral t)) := by
  have hu : Tendsto (fun u : ℝ => max (t-u) 0) atBot atTop :=
    tendsto_atTop.2 fun b => (eventually_le_atBot (t-b)).mono fun u hu =>
      le_trans (by linarith : b ≤ t-u) (le_max_left _ _)
  have hg : 0 < gap ν := by unfold gap; positivity
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (hu.const_mul_atTop hg))
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun u => h.error hν u t)
  simpa only [zero_mul] using he.mul_const ‖h.integral 0‖

end Kawasaki.Convolution

