import Kawasaki.EnergyIntegratedLimit
import Kawasaki.MomentCauchy

/-! No loss of mass under almost sure convergence with a uniform second moment. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S A : Ω → ℝ} {K t u x y : ℝ}


theorem integral_centered_square [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hs : Integrable (fun w => f w ^ 2) P) (c : ℝ) :
    Integrable (fun w => (f w - c)^2) P ∧
    (∫ w, (f w - c)^2 ∂P) = (∫ w, f w^2 ∂P) - 2*c*(∫ w, f w ∂P) + c^2 := by
  have hm := hf.const_mul (2*c)
  simp_rw [show ∀ x : ℝ, (x-c)^2 = x^2 - 2*c*x + c^2 from fun x => by ring]
  refine ⟨(hs.sub hm).add (integrable_const _),?_⟩
  have hd : Integrable (fun w => f w^2 - 2*c*f w) P := hs.sub hm
  rw [integral_add hd (integrable_const _),integral_sub hs hm,integral_const_mul,
    integral_const,probReal_univ,one_smul]

theorem normalized_limit [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hm : ∀ n, Measurable (f n)) (hp : ∀ n w, 0 ≤ f n w) (hi : ∀ n, Integrable (f n) P)
    (he : ∀ n, (∫ w, f n w ∂P) = 1)
    (hs : ∀ n, Integrable (fun w => f n w^2) P ∧ (∫ w, f n w^2 ∂P) ≤ K)
    (hg : Measurable g) (hl : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Integrable g P ∧ (∫ w, g w ∂P) = 1 := by
  obtain ⟨hu,ha⟩ := fatou_moment hm hp hi (Eventually.of_forall fun n => (he n).le) hg hl
  have hb := fatou_moment (fun n => (hm n).pow_const 2) (fun _ _ => sq_nonneg _)
    (fun n => (hs n).1) (Eventually.of_forall fun n => (hs n).2) (hg.pow_const 2)
    (hl.mono fun _ h => h.pow 2)
  refine ⟨hu,ha.antisymm ?_⟩
  by_contra! hlt
  let c := (K+1)/(2*(1-∫ w, g w ∂P))
  have hc : 2*c*(1-∫ w, g w ∂P) = K+1 := by
    rw [mul_comm 2,mul_assoc,div_mul_cancel₀]
    exact (mul_pos zero_lt_two (sub_pos.mpr hlt)).ne'
  have ht (n) := integral_centered_square (hi n) (hs n).1 c
  have hd (n) : (∫ w, (f n w - c)^2 ∂P) ≤ K-2*c*1+c^2 := by
    rw [(ht n).2,he]
    exact add_le_add (sub_le_sub (hs n).2 le_rfl) le_rfl
  have hh := (fatou_moment (fun n => ((hm n).sub measurable_const).pow_const 2)
    (fun _ _ => sq_nonneg _) (fun n => (ht n).1) (Eventually.of_forall hd)
    ((hg.sub measurable_const).pow_const 2) (hl.mono fun _ h => (h.sub_const c).pow 2)).2
  rw [(integral_centered_square hu hb.1 c).2] at hh
  linarith [show 0 ≤ ∫ w, g w ^ 2 ∂P from integral_nonneg (fun _ => sq_nonneg _)]

end Kawasaki.Energy

