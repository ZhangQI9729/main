import Kawasaki.LimitWick
import Kawasaki.EquilibriumBracket

/-! From L⁸ time convergence of the cube to uniform convergence
of the scalar primitive. No stationarity is used. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki
variable {W E : Type} [NormedAddCommGroup E] {T : ℝ}
    {X Y : W × ℝ → E}

def timeCost (T : ℝ) := ((volume.restrict (Ioc 0 T)) univ ^ ((1:ℝ) - 1/8)).toReal

theorem l8_l1 {w : W} (hx : MemLp (fun t => X (w,t)) 8 (volume.restrict (Ioc 0 T)))
    (hy : MemLp (fun t => Y (w,t)) 8 (volume.restrict (Ioc 0 T))) :
    (∫ t in Ioc 0 T, ‖X (w,t) - Y (w,t)‖) ≤
      dist (asTimeLp (volume.restrict (Ioc 0 T)) 8 X w)
        (asTimeLp (volume.restrict (Ioc 0 T)) 8 Y w) * timeCost T := by
  have hp : (1:ℝ≥0∞) ≤ 8 := by norm_num
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hx.sub hy).aestronglyMeasurable
  simp only [ENNReal.toReal_one,ENNReal.toReal_ofNat,div_one] at he
  rw [asTimeLp_eq hx,asTimeLp_eq hy,Lp.dist_edist,Lp.edist_toLp_toLp,timeCost,
    ← ENNReal.toReal_mul]
  exact le_trans (integral_norm_eq_lintegral_enorm (hx.sub hy).aestronglyMeasurable).le (by
    rw [
      ← eLpNorm_one_eq_lintegral_enorm]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hx.sub hy).2.ne
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne) he)

theorem time_cont_lp {f : ℝ → E} (hc : ContinuousOn f (Ici 0)) (T : ℝ) :
    MemLp f 8 (volume.restrict (Ioc 0 T)) := by
  have he := hc.mono (Icc_subset_Ici_self (a := (0:ℝ)) (b := T))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  refine MemLp.of_bound ((he.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hC _ (Ioc_subset_Icc_self ht)

variable [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]

theorem uniform_of_distance {G : Type} [MetricSpace G] {A : ℝ → W → ℝ} {B : ℕ → ℝ → W → ℝ}
    {U : ℕ → W → G} {V : W → G} (h : TendstoInMeasure P U atTop V)
    {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ j, ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, dist (A t w) (B j t w) ≤ C * dist (U j w) (V w)) :
    UniformProb P T B A := by
  intro δ hδ
  have hp : 0 < C+1 := by positivity
  have hu := (tendstoInMeasure_iff_dist.mp h) (δ/(C+1)) (by positivity)
  have ht := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp hu
  rw [ENNReal.toReal_zero] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) ?_ ht
  intro j
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [he j] with w hw
  rintro ⟨t,ht',hd⟩
  exact (div_le_iff₀' hp).mpr ((hd.le.trans (hw t ht')).trans
    (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg))

end Kawasaki
