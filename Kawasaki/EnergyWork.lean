import Kawasaki.EnergyProjection

/-! Coercivity for the actual mode drifts. The linear branch requires no Wick data. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}

def powerSize (χ D : ℝ) (J : ℕ) (z : Rough H) :=
  if χ = 0 then 0 else quadCost*‖wickAt D 2 J z‖
def residualSq (χ D : ℝ) (J : ℕ) (x f : Rough H) :=
  if χ = 0 then 0 else ‖remainder D J x f‖^2
def growth (C ν A χ D : ℝ) (J : ℕ) (z : Rough H) (G : ℝ) :=
  Energy.factor C ν A χ (fieldSize z) (powerSize χ D J z) G
def residualCost (C ν χ : ℝ) := 2 * loss C ν χ * quadCost^2

def work (ν A χ : ℝ) (J : ℕ) (x y f g : Rough H) :=
  ∑ i ∈ cut (2*J), project J (x-y) i / rate i *
    (filterMode ρ J i * (velocity ν A χ i x f - velocity ν A χ i y g))

theorem residual_nn (χ D : ℝ) (J : ℕ) (x f : Rough H) : 0 ≤ residualSq χ D J x f := by
  unfold residualSq; split <;> positivity

theorem growth_nn (C A χ D : ℝ) (J : ℕ) (z : Rough H) (hn : 0 < ν) (hG : 0 ≤ G) :
    0 ≤ growth C ν A χ D J z G :=
  add_nonneg (mul_nonneg (by positivity) (penalty_nn _ _ hG)) (by positivity)

theorem residualCost_nn (C χ : ℝ) (hn : 0 < ν) : 0 ≤ residualCost C ν χ := by
  unfold residualCost loss; positivity

theorem velocity_mode (ν A χ : ℝ) (i : RealMode) (x f : Rough H) :
    velocity ν A χ i x f = -ν*rate i^2*Comparison.mode i x +
      A*rate i*Comparison.mode i x - χ*rate i*Comparison.mode i f := by
  simp only [velocity,Comparison.mode,RealMode.read,body,mul_sub,
    mul_left_comm (phase i.2) (χ : ℂ),mul_left_comm (phase i.2) (A : ℂ),
    Complex.sub_re,Complex.re_ofReal_mul]
  ring

theorem work_eq (ν A χ : ℝ) (J : ℕ) (x y f g : Rough H) :
    work ν A χ J x y f g =
      -ν*gradient J (x-y) + A*normSq J (x-y) -
        χ*(∑ i ∈ cut (2*J), project J (x-y) i * project J (f-g) i) := by
  simp only [work,gradient,grad,normSq,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,project_sub,Pi.sub_apply]
  simp only [project_eq,velocity_mode]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := rate_pos i
  field_simp; ring

theorem factor_mono (C A χ : ℝ) (hn : 0 < ν) {Z Z' U U' G : ℝ} (hz : 0 ≤ Z) (hz' : Z ≤ Z')
    (hu : 0 ≤ U) (hu' : U ≤ U') :
    Energy.factor C ν A χ Z U G ≤ Energy.factor C ν A χ Z' U' G := by
  unfold Energy.factor penalty
  gcongr

theorem Dual.work_bound (h : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hJ : 0 < J) (hx : RealAt M x) (hy : RealAt M y) (hz : RealAt M z)
    (hf : RealSpectrum (data f)) (hg : RealSpectrum (data g)) (hG : 0 ≤ G)
    (he : z = y ∨ 4 * (gradient J (x-z) + gradient J (y-z)) ≤ G) (A D : ℝ) :
    work ν A χ J x y f g + ν/2*gradient J (x-y) + χ/4*quartic J (x-y) ≤
      growth C ν A χ D J z G * mSq J (x-y) +
      residualCost C ν χ * (residualSq χ D J x f + residualSq χ D J y g) := by
  rw [work_eq]
  by_cases hc' : χ = 0
  · subst χ
    have hl := pay_linear A hn (mSq_nn J (x-y))
      (waves_interp (J := 2*J) (N := 2*J) le_rfl (project J (x-y)))
    rw [waves_two le_rfl] at hl
    have hg' := one_le_grad (J := 2*J) (N := 2*J) le_rfl (project J (x-y))
    have hg'' := gradient_nn J (x-y)
    change A*normSq J (x-y) ≤ _ at hl
    change _ ≤ 2 * gradient J (x-y) at hg'
    rw [growth,Energy.factor]
    simp only [residualSq,if_true]
    have hh := mul_nonneg (penalty_nn (K := threshold C ν 0) (fieldSize z)
      (powerSize 0 D J z) hG) (mSq_nn J (x-y))
    linarith [mul_le_mul_of_nonneg_left hg' hn.le,mul_nonneg hn.le hg'',mul_nonneg hn.le hh]
  apply (grid_work h hn hc hJ hx hy hz hf hg hG he A D).trans
  have hN : 6*J ≤ quadN J := by unfold quadN; omega
  simp only [growth,powerSize,if_neg hc',residualSq]
  apply add_le_add (mul_le_mul_of_nonneg_right
    (factor_mono _ _ _ hn (size_nonneg _ _) (size_val hJ (by omega) hz.2)
      (size_nonneg _ _) (size_poly (by omega) hz.2 D)) (mSq_nn _ _)) _
  have hl : 0 ≤ loss C ν χ := by unfold loss; positivity
  have hq := quad_pos
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_nonneg _ _)
    ((size_residue hJ hN hx.2 hy.2 hf hg D).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hq.le)) 2) hl).trans
  rw [mul_pow,residualCost]
  have hb (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _ _) (sq_nonneg _)) hl).trans_eq
    (by ring)

end Kawasaki.Energy

