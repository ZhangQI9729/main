import Kawasaki.EnergyPrepared
import Kawasaki.EnergyGronwall

/-! A difference driven by an absolutely continuous translation in
the whitened spatial coordinates. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
  {b c e : ℝ → Phase} {k j r : ℝ → ℝ}

def Shifted (ν A χ T : ℝ) (x y f g : ℝ → Rough H) (b : ℝ → Phase) :=
  ∀ i t, t ∈ Icc 0 T →
    obs ν A χ i x f t - obs ν A χ i y g t =
      ∫ r, √(rate i)*b r i ∂timeLaw t

theorem eval_le (x : Phase) (i : RealMode) : ‖x i‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_eq_abs,sq_abs,← (phase_square x).tsum_eq]
  exact (phase_square x).summable.le_tsum i (fun _ _ => sq_nonneg _)

theorem signal_int (hb : MemLp b 2 (timeLaw T)) (i : RealMode) :
    Integrable (fun r => √(rate i) * b r i) (timeLaw T) := by
  apply Integrable.const_mul
  exact (hb.integrable (by norm_num)).norm.mono'
    ((phase_eval i).comp_aestronglyMeasurable hb.aestronglyMeasurable)
    (ae_of_all _ fun r => eval_le (b r) i)

theorem Ready.velocity_int (hx : Ready M D χ T φ x f) (ν A : ℝ) (i : RealMode) :
    Integrable (fun r => velocity ν A χ i (x r) (f r)) (timeLaw T) := by
  have hv : Integrable (fun t => Comparison.mode i (f t)) (timeLaw T) :=
    ((coeff_int hx.cube (-i.1.val)).const_mul (phase i.2)).re
  have hu := (time_cont_lp ((Comparison.mode_cont H i).comp hx.cont).continuousOn T).integrable
    (by norm_num)
  simp only [velocity_mode]
  exact ((hu.const_mul _).add (hu.const_mul _)).sub (hv.const_mul _)

def slope (ν A χ : ℝ) (J : ℕ) (i : RealMode) (x y f g : Rough H) (u : Phase) :=
  filterMode ρ J i * (velocity ν A χ i x f - velocity ν A χ i y g + √(rate i)*u i)

theorem Shifted.mode_change (h : Shifted ν A χ T x y f g b)
    (hx : Ready M D χ T φ x f) (hy : Ready M D χ T φ y g)
    (hb : MemLp b 2 (timeLaw T)) (J : ℕ) (i : RealMode) :
    Changes T (fun t => project J (x t-y t) i)
      (fun t => slope ν A χ J i (x t) (y t) (f t) (g t) (b t)) := by
  have hi := hx.velocity_int ν A i
  have hj := hy.velocity_int ν A i
  have hu := signal_int hb i
  refine ⟨((hi.sub hj).add hu).const_mul _,fun t ht => ?_⟩
  have he := h i t ht
  rw [obs,obs,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1] at he
  have hm := time_le ht.2
  simp only [slope,project_sub,Pi.sub_apply]
  simp only [project_eq]
  erw [integral_const_mul,integral_add ((hi.sub hj).mono_measure hm) (hu.mono_measure hm),
    integral_sub (hi.mono_measure hm) (hj.mono_measure hm)]
  unfold timeLaw at *
  linear_combination filterMode ρ J i * he

end Kawasaki.Energy

