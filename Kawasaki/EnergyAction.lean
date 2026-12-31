import Kawasaki.EnergyGrowth

/-! Integrated forcing cost and its cutoff limit. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
  {b c e : ℝ → Phase} {k j r : ℝ → ℝ}

def action (T : ℝ) (b : ℝ → Phase) := accum (fun r => ‖b r‖^2) T

theorem action_nn (T : ℝ) (b : ℝ → Phase) : 0 ≤ action T b :=
  accum_nonneg (fun _ => sq_nonneg _) _

theorem action_int (hb : MemLp b 2 (timeLaw T)) :
    Integrable (fun r => ‖b r‖^2) (timeLaw T) :=
  (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb

def offset (k : ℝ → ℝ) (b : ℝ → Phase) (x y : ℝ → Rough H) (s : ℝ) :=
  b s + k s • loc (x s-y s)

def errors (C ν χ D : ℝ) (J : ℕ) (x y f g : ℝ → Rough H) (e : ℝ → Phase) (r : ℝ) :=
  ‖e r‖^2 + 2*residualCost C ν χ *
    (residualSq χ D J (x r) (f r) + residualSq χ D J (y r) (g r))

theorem errors_nn (C χ D : ℝ) (hn : 0 < ν)
    (J : ℕ) (x y f g : ℝ → Rough H) (e : ℝ → Phase) (r : ℝ) :
    0 ≤ errors C ν χ D J x y f g e r :=
  add_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (by norm_num) (residualCost_nn _ _ hn))
    (add_nonneg (residual_nn _ _ _ _ _) (residual_nn _ _ _ _ _)))

theorem errors_int (C ν : ℝ) (hJ : 0 < J)
    (hx : Ready M D χ T φ x f) (hy : Ready M D χ T φ y g) (he : MemLp e 2 (timeLaw T)) :
    Integrable (errors C ν χ D J x y f g e) (timeLaw T) :=
  (action_int he).add (((residue_int hJ hx.cont hx.cube χ D).add
    (residue_int hJ hy.cont hy.cube χ D)).const_mul _)

theorem errors_limit (C ν : ℝ) (hφ : StrictMono φ)
    (hx : Ready M D χ T φ x f) (hy : Ready M D χ T φ y g) (he : MemLp e 2 (timeLaw T)) :
    Tendsto (fun n => accum (errors C ν χ D (φ n) x y f g e) T) atTop (𝓝 (action T e)) := by
  have h := ((Tendsto.add hx.res hy.res).const_mul (2*residualCost C ν χ)).const_add (action T e)
  rw [add_zero,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
  have hi := residue_int hn hx.cont hx.cube χ D
  have hj := residue_int hn hy.cont hy.cube χ D
  unfold accum errors
  erw [integral_add (action_int he) ((hi.add hj).const_mul _),integral_const_mul,
    integral_add hi hj]
  rfl

def amp (C ν A χ D : ℝ) (J : ℕ) (z : ℝ → Rough H) (r : ℝ → ℝ) (s : ℝ) :=
  1+2*growth C ν A χ D J (z s) (r s)

theorem amp_nn (C A χ D : ℝ) (hn : 0 < ν) (J : ℕ) (z : ℝ → Rough H) (hr : ∀ s, 0 ≤ r s)
    (s : ℝ) : 0 ≤ amp C ν A χ D J z r s :=
  add_nonneg zero_le_one (mul_nonneg (by norm_num) (growth_nn _ _ _ _ _ _ hn (hr s)))

theorem amp_int (C ν A χ D : ℝ) (J : ℕ) (hz : Continuous z) (hr : Continuous r) (T : ℝ) :
    Integrable (amp C ν A χ D J z r) (timeLaw T) := by
  unfold amp; simp_rw [rate_eq]
  exact time_int (((baseRate_cont _ _ _ _ _ _ _).comp hz).add (continuous_const.mul hr)) _

theorem amp_accum (C ν A χ D : ℝ) (J : ℕ) (hz : Continuous z) (hr : Continuous r) (T : ℝ) :
    accum (amp C ν A χ D J z r) T =
      accum (fun t => baseRate C ν A χ D J (z t)) T + multCost C ν χ*accum r T := by
  unfold accum amp; simp_rw [rate_eq]
  exact (integral_add (time_int ((baseRate_cont H C ν A χ D J).comp hz) T)
    ((time_int hr T).const_mul _)).trans (congrArg (_ + ·) (integral_const_mul _ _))

end Kawasaki.Energy

