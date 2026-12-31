import Kawasaki.QuarticBound

/-! §7, l:gibbs-integrability (i). The positive quartic coefficient
gives finite moments of every order for the exponential weight. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos RealMode
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {N m p J l n : ℕ}

variable {E E₂ E₄ : Spectrum → ℝ}

theorem EnergyLimit.moments (he : EnergyLimit M D m E) (H : Cutoff ρ) (hD : 0 < D)
    (hm : m ≤ 4) : AllLp (reference M D) E := by
  obtain ⟨Y,hy,hY⟩ := energy_exists H M hD hm
  exact fun p hp => (hY p hp).ae_eq (hy.agrees he)

theorem EnergyLimit.remainder (he : EnergyLimit M D m E) (H : Cutoff ρ) (hD : 0 < D)
    (hm : m ≤ 4) : ∃ B, Nelson.Remainder (reference M D)
      (fun n x => E x-sharpEnergy D m (2^n) x) B := by
  obtain ⟨B,hB,h⟩ := he.tail H hD hm
  exact ⟨B,hB,fun n => (((he.moments H hD hm).sub
    (sharp_lp H M D m (2^n))).npow _).integrable,fun n => h n _ (Nelson.order_pos n)⟩

theorem quartic_weight (H : Cutoff ρ) (hD : 0 < D) (r : ℝ) (hq : 0 < q)
    (h₂ : EnergyLimit M D 2 E₂) (h₄ : EnergyLimit M D 4 E₄) :
    Integrable (fun x => exp (r*E₂ x-q*E₄ x)) (reference M D) := by
  obtain ⟨B,hu⟩ := h₂.remainder H hD (by norm_num)
  obtain ⟨B',hw⟩ := h₄.remainder H hD le_rfl
  obtain ⟨C,hC,h⟩ := upper_dyadic hD r hq
  refine Nelson.integrable_exp
    ((measurable_const.mul h₂.1).sub (measurable_const.mul h₄.1))
    (by positivity : 0 < C+(|r|+q)) hu hw ?_
  intro n x hU hW
  have ha : r*(E₂ x-sharpEnergy D 2 (2^n) x) ≤ |r| := (le_abs_self (r*(E₂ x-sharpEnergy D 2 (2^n) x))).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hU)
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp hW).1 hq.le
  have hh := le_mul_of_one_le_right (show 0 ≤ |r|+q by positivity)
    (one_le_pow₀ (by simp : (1:ℝ) ≤ n+1) (n := 2))
  rw [Nelson.cap,Nelson.order_cast]
  linarith [h n x]

theorem quartic_moments (H : Cutoff ρ) (hD : 0 < D) (r : ℝ) (hq : 0 < q)
    (h₂ : EnergyLimit M D 2 E₂) (h₄ : EnergyLimit M D 4 E₄) :
    AllLp (reference M D) (fun x => exp (r*E₂ x-q*E₄ x)) := by
  apply AllLp.of_pow ((measurable_const.mul h₂.1).sub
    (measurable_const.mul h₄.1)).exp.aestronglyMeasurable
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have he (x : Spectrum) :
      ‖exp (r*E₂ x-q*E₄ x)‖^n = exp (n*r*E₂ x-(n*q)*E₄ x) := by
    rw [Real.norm_of_nonneg (exp_pos _).le,← exp_nat_mul]
    congr 1; ring
  simp_rw [he]
  exact quartic_weight H hD _ (by positivity) h₂ h₄

theorem potential_moments (H : Cutoff ρ) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (hχ : 0 < χ) (A : ℝ)
    (he : EnergyLimit M (wickScale a d ν) 4 E₄) :
    AllLp (reference M (wickScale a d ν)) (fun x => exp (potential M a d ν A χ E₄ x)) :=
  quartic_moments H (scale_pos ha hd hν) _ (by positivity)
    ⟨energy_meas _ _,sharp_limit (scale_pos ha hd hν) M⟩ he

end Kawasaki.Wick
