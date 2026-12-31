import Kawasaki.NelsonBound

/-! A deterministic upper bound on the logarithmic weight for every
input spectrum. There is no sign restriction on the quadratic term. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos RealMode
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {N m p J l n : ℕ}

theorem quartic_compare (r : ℝ) (hq : 0 < q) (x c : ℝ) :
    r*H 2 x c - q*H 4 x c ≤ (6*q+1)*c^2 + (r^2+r^2/(4*q)) := by
  rw [H_two,H_four]
  have he : r*(x^2-3*c) - q*(x^2-3*c)^2 ≤ r^2/(4*q) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (2*q*(x^2-3*c)-r)]
  linarith [sq_nonneg (r-c)]

theorem integrated_upper (r : ℝ) (hq : 0 < q) (D : ℝ) (J : ℕ) (z : Spectrum) :
    r*sharpEnergy D 2 J z - q*sharpEnergy D 4 J z ≤
      (6*q+1)*counterterm D J^2 + (r^2+r^2/(4*q)) := by
  let f := fun v => (trigSum (disk J) z v).re
  have hf : Continuous f := Complex.continuous_re.comp (trigSum _ _).continuous
  have h₂ : Integrable (fun v => H 2 (f v) (counterterm D J)) haarTorus := by
    apply int_of_cont; simp_rw [H_two]; fun_prop
  have h₄ : Integrable (fun v => H 4 (f v) (counterterm D J)) haarTorus := by
    apply int_of_cont; simp_rw [H_four]; fun_prop
  have hu := integral_mono ((h₂.const_mul r).sub (h₄.const_mul q)) (integrable_const _)
    (fun v => quartic_compare r hq (f v) (counterterm D J))
  simp only [Pi.sub_apply] at hu
  rw [integral_const,probReal_univ,one_smul,integral_sub (h₂.const_mul r) (h₄.const_mul q),
    integral_const_mul,integral_const_mul] at hu
  exact hu

theorem counterterm_dyadic (hD : 0 < D) (n : ℕ) :
    0 ≤ counterterm D (2^n) ∧ counterterm D (2^n) ≤ ceilingCost (scale D)*((n:ℝ)+1) := by
  have he := free_model hD (sizeAt n)
  have hs : disk (2^n) ⊆ freqBox (sizeAt n) := fun k hk =>
    freqBox_mono (show 2^n ≤ sizeAt n by unfold sizeAt; omega) (Finset.mem_filter.mp hk).1
  exact ⟨Finset.sum_nonneg fun k hk => he.nonneg _ (hs hk),
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k hk _ => he.nonneg k hk)).trans
      (he.sum.trans (mass_dyadic he.pos n))⟩

theorem upper_dyadic (hD : 0 < D) (r : ℝ) (hq : 0 < q) :
    ∃ C > 0, ∀ n : ℕ, ∀ z : Spectrum,
      r*sharpEnergy D 2 (2^n) z - q*sharpEnergy D 4 (2^n) z ≤ C*((n:ℝ)+1)^2 := by
  let B := ceilingCost (scale D)
  have hB := ceiling_pos (free_model hD 0).pos
  refine ⟨(6*q+1)*B^2+(r^2+r^2/(4*q)),by unfold B; positivity,fun n z => ?_⟩
  apply (integrated_upper r hq _ _ _).trans
  obtain ⟨h₁,h₂⟩ := counterterm_dyadic hD n
  conv_rhs => rw [add_mul,mul_assoc,← mul_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) (by positivity))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))

end Kawasaki.Wick
