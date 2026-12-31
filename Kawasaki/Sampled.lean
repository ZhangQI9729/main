import Kawasaki.RangeLimits

/-! §2, l:kac. Sample the radial density with the centre deleted. The
normalization in this file is the inverse of the *punctured* sum. -/
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Kawasaki
variable {N : ℕ} {γ R : ℝ} {F : Plane → ℝ}

structure RadialProfile (F : Plane → ℝ) (R : ℝ) : Prop where
  continuous : Continuous F
  nonneg : ∀ x, 0 ≤ F x
  radial : ∀ x y : Plane, x.1^2 + x.2^2 = y.1^2 + y.2^2 → F x = F y
  support : ∀ x, F x ≠ 0 → x.1^2 + x.2^2 ≤ R^2
  mass : (∫ x, F x) = 1

def moment2 (F : Plane → ℝ) := ∫ x : Plane, F x * x.1^2

theorem box_of_disk {x : Plane} (h : x.1^2 + x.2^2 ≤ R^2) : ‖x‖ ≤ |R| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff,
    ← sq_le_sq, ← sq_le_sq]
  constructor <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem RadialProfile.box (h : RadialProfile F R) : ∀ x, F x ≠ 0 → ‖x‖ ≤ |R| :=
  fun x hx => box_of_disk (h.support x hx)

theorem sup_bound {A : ℝ} (hc : Continuous F) (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |F x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) A).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x => ?_⟩
  by_cases hx : F x = 0
  · rw [hx, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  rw [← Real.norm_eq_abs]
  exact (hC x (by rw [Metric.mem_closedBall, dist_zero_right]; exact hr _ hx)).trans
    (le_max_right _ _)

@[simp] theorem centered_zero : centered (0 : Grid N) = 0 := by
  simpa [index] using (centered_index (N := N) (k := 0) (by simp [InBox]))

@[simp] theorem samplePoint_zero (γ : ℝ) : samplePoint γ 0 = 0 := by
  ext <;> simp [samplePoint]

@[simp] theorem samplePoint_neg (γ : ℝ) (k : Frequency) :
    samplePoint γ (-k) = - samplePoint γ k := by
  ext <;> simp [samplePoint]

def puncturedMass (N : ℕ) (γ : ℝ) (F : Plane → ℝ) := gridMass N γ F - γ^2 * F 0

def sampledWeight (F : Plane → ℝ) (γ : ℝ) (x : Grid N) :=
  if x = 0 then 0 else γ^2 * F (samplePoint γ (centered x))

def sampled (F : Plane → ℝ) (γ : ℝ) (x : Grid N) :=
  sampledWeight F γ x / puncturedMass N γ F

theorem sampledWeight_eq (F : Plane → ℝ) (γ : ℝ) (x : Grid N) :
    sampledWeight F γ x = γ^2 * F (samplePoint γ (centered x)) -
      if x = 0 then γ^2 * F 0 else 0 := by
  by_cases h : x = 0 <;> simp [h, sampledWeight]

theorem sampledWeight_sum (F : Plane → ℝ) (γ : ℝ) :
    ∑ x : Grid N, sampledWeight F γ x = puncturedMass N γ F := by
  simp [sampledWeight_eq, sum_sub_distrib, ← mul_sum, gridMass, puncturedMass]

@[simp] theorem sampled_zero (F : Plane → ℝ) (γ : ℝ) : sampled F γ (0 : Grid N) = 0 :=
  by simp [sampled, sampledWeight]

theorem sampled_sum (hm : 0 < puncturedMass N γ F) :
    ∑ x : Grid N, sampled F γ x = 1 := by
  simp only [sampled, ← sum_div, sampledWeight_sum, div_self hm.ne']

theorem sampled_nonneg (h : ∀ x, 0 ≤ F x) (hm : 0 < puncturedMass N γ F)
    (x : Grid N) : 0 ≤ sampled F γ x := by
  apply div_nonneg _ hm.le
  unfold sampledWeight
  split
  · exact le_rfl
  exact mul_nonneg (sq_nonneg _) (h _)

theorem sampled_ne {x : Grid N} (hx : sampled F γ x ≠ 0) :
    F (samplePoint γ (centered x)) ≠ 0 := by
  intro h
  simp [sampled, sampledWeight, h] at hx

theorem RadialProfile.even (h : RadialProfile F R) (γ : ℝ) (x : Grid N) :
    sampled F γ (-x) = sampled F γ x := by
  have he := h.radial (-(samplePoint γ (centered x))) (samplePoint γ (centered x))
    (by simp)
  simp [sampled, sampledWeight, he]

def sampledKac (h : RadialProfile F R) (hm : 0 < puncturedMass N γ F) : Kac (Grid N) :=
  kernel (sampled F γ) (h.even γ) (sampled_zero F γ) (sampled_nonneg h.nonneg hm)
    (sampled_sum hm)

def Kac.Sampled (K : Kac (Grid N)) (F : Plane → ℝ) (γ : ℝ) : Prop :=
  ∀ x y, K.K x y = sampled F γ (x-y)

theorem sampledKac_eq (h : RadialProfile F R) (hm : 0 < puncturedMass N γ F) :
    (sampledKac h hm).Sampled F γ := fun _ _ => rfl

namespace Kac.Sampled
variable {K : Kac (Grid N)} (hk : K.Sampled F γ)
include hk

theorem row (x : Grid N) : K.K 0 x = sampled F γ x := by
  rw [K.symm, hk, sub_zero]

theorem invariant : K.TranslationInvariant := by
  intro x y a
  rw [hk, hk, add_sub_add_right_eq_sub]

theorem supported (h : RadialProfile F R) : K.Supported γ R := by
  intro x hx
  rw [hk.row] at hx
  exact h.support _ (sampled_ne hx)

theorem isotropic (h : RadialProfile F R) : K.Isotropic := by
  constructor
  · intro x
    have he := h.radial (samplePoint γ (centered ((x.2,x.1) : Grid N)))
      (samplePoint γ (centered x)) (add_comm _ _)
    have hz : ((x.2,x.1) : Grid N) = 0 ↔ x = 0 := by
      simp [Prod.ext_iff, and_comm]
    simp only [hk.row, sampled, sampledWeight, hz, he]
  · intro x
    have he := h.radial (samplePoint γ (centered (flipFirst N x)))
      (samplePoint γ (centered x)) (by
        change scaledFirst γ (flipFirst N x) ^ 2 + scaledSecond γ (flipFirst N x) ^ 2 =
          scaledFirst γ x ^ 2 + scaledSecond γ x ^ 2
        simp)
    have hz : flipFirst N x = 0 ↔ x = 0 := by
      exact (flipFirst N).injective.eq_iff' (by change ((-(0:Grid N).1,(0:Grid N).2) : Grid N) = 0; simp)
    simp only [hk.row, sampled, sampledWeight, hz, he]

theorem contact (h : RadialProfile F R) (x : Grid N) (i : Fin 2) :
    K.K x (x+axes N i) = K.K 0 (axes N 0) := by
  have hx := hk.invariant 0 (axes N i) x
  rw [zero_add, add_comm _ x] at hx
  rw [hx]
  fin_cases i
  · rfl
  · exact (hk.isotropic h).1 (axes N 0)

theorem second :
    K.secondMoment γ = gridMass N γ (fun x => F x * x.1^2) / puncturedMass N γ F := by
  rw [Kac.secondMoment, gridMass, mul_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [hk.row, sampled, sampledWeight]
  split
  · subst x; simp [scaledFirst]
  · change γ^2 * F _ / _ * (γ * (centered x).1)^2 = _ * (F _ * (γ * (centered x).1)^2) / _
    ring

end Kac.Sampled
end Kawasaki
