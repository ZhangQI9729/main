import Kawasaki.InitialChange

/-! The initial tilt changes no future transition kernel. The proof
uses the finite-dimensional Markov property, also at time zero. -/
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure ν]
    [MeasurableSpace S] {π : ProbabilityMeasure S} {X : ℝ → Ω → S}

theorem Chain.change_initial (hx : Chain ℓ μ X) (hr : ℓ.Runs 0)
    (h : InitialChange μ ν (X 0) π) :
    ∃ l : J.Schedule, l.Runs 0 ∧ Chain l ν (forwardPath X) := by
  classical
  let d (x) := ((π : Measure S).rnDeriv (μ.map (X 0)) x).toReal
  let p (x) := ℓ.mass 0 x * d x
  have hp (x) : 0 ≤ p x := mul_nonneg (ℓ.nonneg _ _) ENNReal.toReal_nonneg
  have hi (f : Ω → ℝ) : (∫ w, f w ∂ν) = ∫ w, d (X 0 w) * f w ∂μ := h.integral f
  have h1 : ∑ x, p x = 1 := by
    have he := hi (fun _ => 1)
    simp only [integral_const,probReal_univ,one_smul,mul_one] at he
    exact (hx.marginal 0 d).symm.trans he.symm
  let l := J.fromMass p hp h1
  refine ⟨l,fun t ht => max_eq_right ht,⟨⟨fun _ _ => hx.event _ _,fun D => ?_⟩,
    fun w => (hx.regular w).forward⟩⟩
  constructor
  · intro t _ f
    change (∫ w, f (X (max 0 t) w) ∂ν) = ∑ x, l.mass t x * f x
    rw [hi,hx.two_time (le_max_left 0 t) d f,hr _ (le_max_left _ _),hr 0 le_rfl,sub_zero]
    change _ = ∑ y, (∑ x, p x*J.transition (max 0 t) x y) * f y
    simp only [sum_mul]
    conv_rhs => rw [sum_comm]
    simp only [mul_assoc,← mul_sum,J.transition_apply,p]
  · intro s hs t ht hst F hF f
    let D' := insert 0 (D.image (max 0))
    let G := fun w : ℝ → S => d (w 0) * F (fun r => w (max 0 r))
    have hG : OnPast D' (max 0 s) G := by
      intro w v he
      unfold G
      rw [he 0 (mem_insert_self _ _) (le_max_left _ _)]
      exact congrArg _ (hF _ _ (fun r hr hrs => he _ (mem_insert_of_mem (mem_image_of_mem _ hr))
        (max_le_max le_rfl hrs)))
    have he := (hx.laws D').markov_le (mem_insert_of_mem (mem_image_of_mem (max 0) hs))
      (mem_insert_of_mem (mem_image_of_mem (max 0) ht)) (max_le_max le_rfl hst.le) hG f
    rw [hr _ (le_max_left _ _),hr _ (le_max_left _ _)] at he
    rw [hi,hi]
    simp only [← mul_assoc]
    exact he

end Kawasaki.JumpSystem
