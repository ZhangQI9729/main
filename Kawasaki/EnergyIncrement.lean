import Kawasaki.EnergyWindow

/-! The constant below is uniform in the moment exponent. This is
essential when the exponent is chosen as a function of the tail level. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos RealMode
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {N m p J l n : ℕ}

theorem polynomial_geometric (j : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^j * t^n) atTop (𝓝 0) := by
  have he := (summable_pow_mul_geometric_of_norm_lt_one j
    (by rwa [Real.norm_eq_abs,abs_of_pos ht] : ‖t‖ < 1))
  have hu := ((summable_nat_add_iff 1).mpr he).tendsto_atTop_zero.div_const t
  simp only [zero_div] at hu
  exact hu.congr fun n => by simp [pow_succ,← mul_assoc,ht.ne']

theorem polynomial_fourth :
    ∃ C > 0, ∀ n : ℕ, ((n:ℝ)+1)^4 * ((4:ℝ)⁻¹)^n ≤ C * ((2:ℝ)⁻¹)^n := by
  obtain ⟨C,hC⟩ := (polynomial_geometric 4 (by norm_num : 0 < (2:ℝ)⁻¹)
    (by norm_num)).bddAbove_range
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun n => ?_⟩
  rw [show (4:ℝ)⁻¹ = 2⁻¹ * 2⁻¹ by norm_num,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self n)).trans
    (le_max_left _ _)) (by positivity)

def Increment (M D : ℝ) (m : ℕ) (K : ℝ) :=
  ∀ n l p : ℕ, 2^n ≤ l → l ≤ 2^(n+1) → 0 < p →
    (∫ z, (sharpEnergy D m l z-sharpEnergy D m (2^n) z)^(2*p) ∂reference M D) ≤
      (K*(p:ℝ)^4 * ((2:ℝ)⁻¹)^n)^p

theorem uniform_increment (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) (hm : m ≤ 4) :
    ∃ K > 0, Increment M D m K := by
  obtain ⟨C,hC,hb⟩ := polynomial_fourth
  let V := scale D
  have hv : 0 < V := by unfold V scale; positivity
  have hL := Chaos.loss_nonneg M m (ceilingCost V)
  refine ⟨1 + Chaos.loss M m (ceilingCost V) * V * C,by positivity,?_⟩
  intro n l p hl hl' hp
  have ht : 8*l ≤ sizeAt n := by rw [pow_succ] at hl'; unfold sizeAt; omega
  apply (energy_compare H M hD hm hp (by positivity) hl ht).trans
  have h₁ := Chaos.loss_nonneg M m (Chaos.massCost V (sizeAt n))
  have h₂ := change_nonneg hv (2^n)
  apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg h₁ (by positivity)) h₂)
  have he : Chaos.loss M m (Chaos.massCost V (sizeAt n)) ≤
      Chaos.loss M m (ceilingCost V) * ((n:ℝ)+1)^4 := by
    have hd : 0 ≤ translationCost m M := sq_nonneg _
    have hg := zero_le_one.trans (mass_ge hv (sizeAt n))
    apply le_trans (b := Chaos.loss M m (ceilingCost V * ((n:ℝ)+1)))
    · unfold Chaos.loss; gcongr; exact mass_dyadic hv n
    unfold Chaos.loss; rw [mul_pow]; exact le_of_eq (by ring)
  rw [change_dyadic]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (p:ℝ)^4)) (by positivity : 0 ≤ V*((4:ℝ)⁻¹)^n)).trans
  linarith [mul_le_mul_of_nonneg_left (hb n)
    (by positivity : 0 ≤ Chaos.loss M m (ceilingCost V)*V*(p:ℝ)^4),
    show 0 ≤ (p:ℝ)^4 * ((2:ℝ)⁻¹)^n by positivity]

end Kawasaki.Wick
