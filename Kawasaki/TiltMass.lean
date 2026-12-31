import Kawasaki.QuadraticBound
import Kawasaki.MomentCauchy

/-! Preservation of total mass under a uniform moment bound p > 1.
Apply Fatou a second time to the nonnegative function
ε x^p - x + C, avoiding any integrability assumption on the limit. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Quadratic
variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r v w p q C c : ℝ} {a d ν A M : ℝ}

theorem penalty (hp : 1 < p) {ε x : ℝ} (he : 0 < ε) (hx : 0 ≤ x) :
    0 ≤ ε*x^p-x+(ε⁻¹)^((p-1)⁻¹) := by
  rcases le_total x ((ε⁻¹)^((p-1)⁻¹)) with h|h
  · linarith [mul_nonneg he.le (Real.rpow_nonneg hx p)]
  have ht := Real.rpow_le_rpow (by positivity) h (sub_nonneg.mpr hp.le)
  rw [Real.rpow_inv_rpow (by positivity) (by linarith : p-1 ≠ 0)] at ht
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hx) he.le
  rw [← Real.rpow_add_one (by exact lt_of_lt_of_le (by positivity) h : 0 < x).ne',sub_add_cancel,
    ← mul_assoc,mul_inv_cancel₀ he.ne',_root_.one_mul] at h₁
  exact add_nonneg (sub_nonneg.mpr h₁) (by positivity)

variable [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
theorem mass_limit (hp : 1 < p) (hC : 0 < C)
    (hm : ∀ n, Measurable (f n)) (hm' : Measurable g)
    (hn : ∀ n x, 0 ≤ f n x) (hg : ∀ x, 0 < g x)
    (hi : ∀ n, Integrable (f n) P) (h1 : ∀ n, ∫ x, f n x ∂P = 1)
    (hb : ∀ n, Integrable (fun x => f n x^p) P ∧ (∫ x, f n x^p ∂P) ≤ C)
    (hl : ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable g P ∧ (∫ x, g x ∂P) = 1 := by
  obtain ⟨hig,hg'⟩ := fatou_moment hm hn hi (Eventually.of_forall fun n => (h1 n).le) hm' hl
  have hl' : ∀ᵐ x ∂P, Tendsto (fun n => f n x ^ p) atTop (𝓝 (g x ^ p)) :=
    hl.mono fun x hx => hx.rpow_const (Or.inl (hg x).ne')
  have hi' := (fatou_moment (fun n => (hm n).pow_const p)
    (fun n x => Real.rpow_nonneg (hn n x) p) (fun n => (hb n).1)
    (Eventually.of_forall fun n => (hb n).2) (hm'.pow_const p) hl').1
  refine ⟨hig,le_antisymm hg' (le_of_forall_pos_le_add ?_)⟩
  intro ε he
  let a := ε/C
  have ha : 0 < a := div_pos he hC
  let B := (a⁻¹)^((p-1)⁻¹)
  have hu (n : ℕ) : (∫ x, a*f n x^p-f n x+B ∂P) ≤ ε-1+B := by
    have hif := (hb n).1.const_mul a
    rw [integral_add (hif.sub' (hi n)) (integrable_const _),
      integral_sub hif (hi n),integral_const_mul,h1,integral_const,probReal_univ,one_smul]
    have hh := mul_le_mul_of_nonneg_left (hb n).2 ha.le
    rw [show a*C = ε by unfold a; field_simp] at hh
    linarith
  have ht := fatou_moment (μ := P) (f := fun n x => a*f n x^p-f n x+B)
    (g := fun x => a*g x^p-g x+B) (fun n => by have := hm n; fun_prop)
    (fun n x => penalty hp ha (hn n x))
    (fun n => ((((hb n).1.const_mul a).sub (hi n)).add (integrable_const _)))
    (Eventually.of_forall hu) (by fun_prop) (by
      filter_upwards [hl,hl'] with x hx hx'
      exact (((hx'.const_mul a).sub hx).add_const B))
  have ht' := ht.2
  rw [integral_add ((hi'.const_mul a).sub' hig) (integrable_const _),
    integral_sub (hi'.const_mul a) hig,integral_const_mul,integral_const,probReal_univ,one_smul] at ht'
  linarith [mul_nonneg ha.le (integral_nonneg (μ := P) fun x => Real.rpow_nonneg (hg x).le p)]

end Kawasaki.Quadratic
