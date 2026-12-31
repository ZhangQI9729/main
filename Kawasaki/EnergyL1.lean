import Kawasaki.EnergyCubicUniform

/-! The L¹ topology for time-dependent Fourier coordinates. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {F G : ℝ → ℝ} {P Q : ℝ → Rough H} {U V : Lp ℝ 1 (timeLaw T)}

theorem l1_distance (U V : Lp ℝ 1 (timeLaw T)) :
    dist U V = ∫ t, |U t-V t| ∂timeLaw T := by
  rw [dist_eq_norm,Lp.norm_def,toReal_eLpNorm (Lp.aestronglyMeasurable _),
    lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable _)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub U V] with t ht
  rw [ht,Pi.sub_apply,norm_eq_abs]

theorem packed_dist (hf : Integrable F (timeLaw T)) (hg : Integrable G (timeLaw T)) :
    dist (hf.toL1 F) (hg.toL1 G) = ∫ t, |F t-G t| ∂timeLaw T := by
  rw [l1_distance]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1,hg.coeFn_toL1] with t h h'
  rw [h,h']

def packedCube (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M : ℝ) (J : ℕ) (i : RealMode)
    (X : Trajectory T) : Lp ℝ 1 (timeLaw T) :=
  (time_int (cubicPath_cont ht ρ D M J i X) T).toL1 _

theorem l1_int (U : Lp ℝ 1 (timeLaw T)) : Integrable (fun t => U t) (timeLaw T) :=
  memLp_one_iff_integrable.mp (Lp.memLp U)

theorem l1_prefix (hs : s ≤ T) :
    Continuous (fun U : Lp ℝ 1 (timeLaw T) => ∫ t, U t ∂timeLaw s) := by
  apply LipschitzWith.continuous (K := 1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro U V
  rw [NNReal.coe_one,one_mul,Real.dist_eq,l1_distance,
    ← integral_sub ((l1_int U).mono_measure (time_le hs)) ((l1_int V).mono_measure (time_le hs))]
  exact abs_integral_le_integral_abs.trans (time_integral_le hs ((l1_int U).sub (l1_int V)).abs
    (ae_of_all _ fun _ => abs_nonneg _))

theorem packed_prefix (hs : s ≤ T) (hf : Integrable F (timeLaw T)) :
    (∫ t, hf.toL1 F t ∂timeLaw s) = ∫ t, F t ∂timeLaw s :=
  integral_congr_ae (hf.coeFn_toL1.filter_mono (ae_mono (time_le hs)))

end Kawasaki.Energy

