import Kawasaki.TiltProjection
import Kawasaki.NormalSums

/-! L² orthogonality of the centered mode energies. No expansion of
an infinite product is used. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Quadratic
variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r v w p q C c : ℝ} {a d ν A M : ℝ}
variable {u : ι → ℝ} {S : Finset ι}

theorem eval (u : ι → ℝ) (i : ι) : MeasurePreserving (fun x => x i) (product u) (law (u i)) :=
  measurePreserving_eval_infinitePi _ i

theorem independent (u : ι → ℝ) : iIndepFun (fun i (x : ι → ℝ) => x i) (product u) :=
  iIndepFun_infinitePi (X := fun _ => id) (P := fun i => law (u i)) (fun _ => measurable_id)

theorem allLp (u : ι → ℝ) (i : ι) : AllLp (product u) (fun x => x i) :=
  fun p hp => (memLp_id_gaussianReal' p hp).comp_measurePreserving (eval u i)

theorem termLp (u : ι → ℝ) (i : ι) : AllLp (product u) (fun x => x i^2-u i) := by
  simp only [sq]
  exact ((allLp u i).mul (allLp u i)).sub (AllLp.const _)

def term (u : ι → ℝ) (i : ι) : Lp ℝ 2 (product u) :=
  (termLp u i 2 (by norm_num)).toLp _

theorem term_eq (u : ι → ℝ) (i : ι) : ∀ᵐ x ∂product u, term u i x = x i^2-u i :=
  (termLp u i 2 (by norm_num)).coeFn_toLp

theorem term_mean {i : ι} (hu : 0 < u i) :
    (∫ x, (x i^2-u i) ∂product u) = 0 := by
  have hi : Integrable (fun x => (x i)^2) (product u) :=
    (allLp u i 2 (by norm_num)).integrable_sq
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    ← integral_map (eval u i).measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x^2) _ by fun_prop),(eval u i).map_eq,law]
  have he := variance_fun_id_gaussianReal (μ := 0) (v := (u i).toNNReal)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,
    integral_id_gaussianReal] at he
  simp only [sub_zero,Real.coe_toNNReal _ hu.le] at he
  exact sub_eq_zero.mpr he

theorem term_orthogonal (hu : ∀ i, 0 < u i) {i j : ι} (hij : i ≠ j) :
    inner ℝ (term u i) (term u j) = 0 := by
  rw [random_inner,integral_congr_ae (show (fun x => term u i x * term u j x) =ᵐ[product u]
      fun x => (x i^2-u i)*(x j^2-u j) by
    filter_upwards [term_eq u i,term_eq u j] with x hi hj; rw [hi,hj])]
  have hi : IndepFun (fun x => x i^2-u i) (fun x => x j^2-u j) (product u) :=
    ((independent u).indepFun hij).comp (φ := fun y => y^2-u i)
      (ψ := fun y => y^2-u j) (by fun_prop) (by fun_prop)
  have hh := hi.integral_mul_eq_mul_integral
    (termLp u i 2 (by norm_num)).aestronglyMeasurable
    (termLp u j 2 (by norm_num)).aestronglyMeasurable
  rw [term_mean (hu i),zero_mul] at hh
  exact hh

def squareCost := ∫ x, (x^2-1)^2 ∂gaussianReal 0 1

theorem term_norm {i : ι} (hu : 0 < u i) :
    ‖term u i‖^2 = (u i)^2 * squareCost := by
  have he : law (u i) = (gaussianReal 0 1).map (fun x => √(u i)*x) := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one,law]
    congr 1
    exact NNReal.eq (by simp only [Real.coe_toNNReal _ hu.le,Real.sq_sqrt hu.le]; rfl)
  rw [← real_inner_self_eq_norm_sq,random_inner,
    integral_congr_ae (show (fun x => term u i x * term u i x) =ᵐ[product u]
      fun x => (x i^2-u i)^2 by filter_upwards [term_eq u i] with x hx; rw [hx,← sq]),
    ← integral_map (eval u i).measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => (x^2-u i)^2) _ by fun_prop),
    (eval u i).map_eq,he,integral_map (by fun_prop) (by fun_prop),squareCost,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_pow,Real.sq_sqrt hu.le]
  ring

end Kawasaki.Quadratic
