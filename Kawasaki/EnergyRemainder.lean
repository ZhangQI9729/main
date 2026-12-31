import Kawasaki.EnergyLp

/-! The smooth cubic defect tends to zero in L² along any
subsequence realising the L⁸ convergence of the Wick cube. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}

theorem data_cont (H : Cutoff ρ) : Continuous (data (H := H)) :=
  continuous_pi (coeff_cont _ _)

theorem wickAt_cont (H : Cutoff ρ) (D : ℝ) (m J : ℕ) :
    Continuous (wickAt (H := H) D m J) :=
  (wickField_cont _ _ _ _ _ _).comp (lower_cont H)

theorem approx_cont (H : Cutoff ρ) (J : ℕ) : Continuous (approx (H := H) J) :=
  (smooth_cont _ _ _).comp (data_cont H)

theorem approx_norm (hJ : 0 < J) (x : Rough H) : ‖approx J x‖ ≤ H.smoothC * ‖x‖ :=
  H.smooth_bound (by exact_mod_cast hJ : (1:ℝ) ≤ J) (little_bound _ _ _)

theorem approx_lp (hJ : 0 < J) (hv : MemLp v 8 (timeLaw T)) :
    MemLp (fun t => approx J (v t)) 8 (timeLaw T) := by
  apply (hv.norm.const_mul H.smoothC).mono
    ((approx_cont H J).comp_aestronglyMeasurable hv.aestronglyMeasurable)
  exact ae_of_all _ fun t => (approx_norm hJ _).trans (le_abs_self _)

theorem approx_limit (hv : MemLp v 8 (timeLaw T)) :
    Tendsto (fun J => ∫ t, ‖approx J (v t)-v t‖^2 ∂timeLaw T) atTop (𝓝 0) := by
  have ht : Integrable (fun t => (H.smoothC+1)^2*‖v t‖^2) (timeLaw T) :=
    (two_pow hv).const_mul _
  rw [← integral_zero (μ := timeLaw T) (G := ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ ht
  · exact ae_of_all _ fun t => by
      have he := (smooth_tendsto H roughOrder (v t)).comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def,approx,data] using ((he.sub_const (v t)).norm.pow 2)
  · filter_upwards [eventually_gt_atTop 0] with J hJ
    exact (two_pow ((approx_lp hJ hv).sub hv)).aestronglyMeasurable
  filter_upwards [eventually_gt_atTop 0] with J hJ
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (approx_norm hJ _) le_rfl)

theorem residue_int (hJ : 0 < J) (hx : Continuous x) (hv : MemLp v 8 (timeLaw T))
    (χ D : ℝ) : Integrable (fun t => residualSq χ D J (x t) (v t)) (timeLaw T) := by
  by_cases hc : χ = 0
  · simp [residualSq,hc]
  simp only [residualSq,if_neg hc]
  exact two_pow ((approx_lp hJ hv).sub (time_cont_lp
    ((wickAt_cont H D 3 J).comp hx).continuousOn T))

theorem residue_limit (hφ : StrictMono φ) (hx : Continuous x) (hv : MemLp v 8 (timeLaw T))
    (h : χ ≠ 0 → Tendsto (fun j => ∫ t, ‖wickAt D 3 (φ j) (x t)-v t‖^2 ∂timeLaw T)
      atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t, residualSq χ D (φ j) (x t) (v t) ∂timeLaw T) atTop (𝓝 0) := by
  by_cases hc : χ = 0
  · simp [residualSq,hc]
  have hu := (((approx_limit hv).comp hφ.tendsto_atTop).add (h hc)).const_mul 2
  rw [add_zero,mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => integral_nonneg fun _ => residual_nn _ _ _ _ _)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with j hj
  have ha := two_pow ((approx_lp hj hv).sub hv)
  have hb := two_pow ((time_cont_lp ((wickAt_cont H D 3 (φ j)).comp hx).continuousOn T).sub hv)
  erw [← integral_add ha hb,← integral_const_mul]
  apply integral_mono (residue_int hj hx hv _ _) ((ha.add hb).const_mul 2)
  intro t
  simp only [residualSq,if_neg hc,remainder,Pi.sub_apply,Pi.add_apply]
  have hb (a b c : Rough H) : ‖a-b‖^2 ≤ 2*(‖a-c‖^2+‖b-c‖^2) := by
    have he := norm_sub_le (a-c) (b-c)
    rw [sub_sub_sub_cancel_right] at he
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg (‖a-c‖-‖b-c‖)]
  exact hb _ _ _

end Kawasaki.Energy

