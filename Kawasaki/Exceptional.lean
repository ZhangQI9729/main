import Kawasaki.Replacement

/-! From the thermal moment bound with half the exponent loss to the exceptional
mass required by e:endpoint. -/
open Finset Real
noncomputable section
namespace Kawasaki

theorem annulus_le_inv {b ε : ℝ} (hb : b ≤ 1) (hε : 0 < ε) (h1 : ε ≤ 1) :
    (annulus b ε : ℝ) ≤ ε⁻¹ := by
  unfold annulus
  apply (Nat.floor_le (by positivity)).trans
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge hε h1 (by linarith)

theorem exceptional_order {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ n : ℕ, 0 < n ∧ 8 ≤ ζ / 2 * n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (8 / (ζ / 2))
  have h := (div_lt_iff₀' (by positivity : 0 < ζ/2)).mp hn
  refine ⟨n, ?_, h.le⟩
  have hu : 0 < (n : ℝ) := (by positivity : 0 < 8 / (ζ/2)).trans hn
  exact_mod_cast hu

namespace Kac
variable {I : Type*} [Fintype I] [Nonempty I]
  (k : Kac I) (β : ℝ) (m : ℤ)

def maxField (σ : Config I) := univ.sup' univ_nonempty (fun x => |k.field σ x|)

theorem maxField_ge (σ : Config I) (x : I) : |k.field σ x| ≤ k.maxField σ :=
  le_sup' (fun y => |k.field σ y|) (mem_univ x)

theorem maxField_nonneg (σ : Config I) : 0 ≤ k.maxField σ := by
  obtain ⟨x⟩ := ‹Nonempty I›
  exact (abs_nonneg _).trans (k.maxField_ge σ x)

variable [DecidableEq I]

theorem bad_mass_markov {T : ℝ} (ht : 0 ≤ T) (n : ℕ) :
    (∑ σ, (k.gibbs β m σ - k.goodWeight β m T σ)) * T^n ≤
      ∑ σ, k.gibbs β m σ * (k.maxField σ)^n := by
  rw [sum_mul]
  refine sum_le_sum fun σ _ => ?_
  unfold goodWeight
  split
  · rw [sub_self, zero_mul]
    exact mul_nonneg (k.gibbs_nonneg _ _ _) (pow_nonneg (k.maxField_nonneg _) _)
  · rename_i h
    push Not at h
    obtain ⟨x,hx⟩ := h
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (hx.le.trans (k.maxField_ge _ x)) n)
      (k.gibbs_nonneg _ _ _)

theorem bad_mass_power {γ ε ζ C r : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (h1 : ε ≤ 1) (hC : 0 ≤ C) {n : ℕ} (hn : r ≤ ζ/2 * n)
    (hm : ∑ σ, k.gibbs β m σ * (k.maxField σ)^n ≤ C * (γ * ε ^ (-ζ/2))^n) :
    ∑ σ, (k.gibbs β m σ - k.goodWeight β m (γ * ε ^ (-ζ)) σ) ≤ C * ε ^ r := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (γ * ε ^ (-ζ))^n)
  refine ((k.bad_mass_markov β m (by positivity) n).trans hm).trans ?_
  have he : γ * ε ^ (-ζ/2) = ε ^ (ζ/2) * (γ * ε ^ (-ζ)) := by
    rw [show -ζ/2 = ζ/2 + -ζ by ring, Real.rpow_add hε]
    ring
  rw [he, mul_pow, ← Real.rpow_mul_natCast hε.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hε h1 hn) hC) (by positivity)

theorem bad_mass_annulus {γ ε ζ C b : ℝ} (hγ : 0 < γ) (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (hε : 0 < ε) (h1 : ε ≤ 1) {n : ℕ} (hn : 8 ≤ ζ/2 * n)
    (hm : ∑ σ, k.gibbs β m σ * (k.maxField σ)^n ≤ C^4 * (γ * ε ^ (-ζ/2))^n) :
    ∑ σ, (k.gibbs β m σ - k.goodWeight β m (γ * ε ^ (-ζ)) σ) ≤
      (C * ((annulus b ε : ℝ)^2)⁻¹)^4 := by
  have h4 : 0 ≤ C^4 := by positivity
  refine (k.bad_mass_power β m hγ hε h1 h4 hn hm).trans ?_
  rw [mul_pow, inv_pow, ← pow_mul]
  apply mul_le_mul_of_nonneg_left _ h4
  have hl := annulus_pos hb hε h1
  have hi := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ annulus b ε) (annulus_le_inv hb' hε h1) 8
  rw [inv_pow] at hi
  have hv := (inv_le_inv₀ (by positivity) (by positivity)).mpr hi
  rw [inv_inv] at hv
  simpa using hv

end Kac
end Kawasaki

