import Kawasaki.MeanLimit

/-! Moment estimates for products, compensated products and bounded
past multipliers. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X Y : ∀ n, Ω n → ℝ}

def FourthBound (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) :=
  SecondBound μ (fun n w => (X n w)^2)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem second_of_dom (hm : ∀ n, Measurable (X n)) {B : ℝ}
    (hu : ∀ᶠ n in atTop, ∃ g : Ω n → ℝ, Integrable g (μ n) ∧ (∫ w, g w ∂μ n) ≤ B ∧
      ∀ᵐ w ∂μ n, (X n w)^2 ≤ g w) : SecondBound μ X := by
  refine ⟨B,?_⟩
  filter_upwards [hu] with n hn
  obtain ⟨g,hi,hg,he⟩ := hn
  have hj : Integrable (fun w => (X n w)^2) (μ n) := by
    apply hi.mono' ((hm n).pow_const 2).aestronglyMeasurable
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_ : ℝ))] using he
  exact ⟨hj,(integral_mono_ae hj hi he).trans hg⟩

theorem SecondBound.bounded (hm : ∀ n, Measurable (X n)) {C : ℝ}
    (h : ∀ᶠ n in atTop, ∀ᵐ w ∂μ n, |X n w| ≤ C) : SecondBound μ X := by
  apply second_of_dom hm (B := C^2)
  filter_upwards [h] with n hn
  refine ⟨fun _ => C^2,integrable_const _,by simp,?_⟩
  filter_upwards [hn] with w hw
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hw 2

theorem FourthBound.second (h : FourthBound μ X) (hm : ∀ n, Measurable (X n)) : SecondBound μ X := by
  obtain ⟨C,hc⟩ := h
  apply second_of_dom hm (B := C+1)
  filter_upwards [hc] with n hn
  refine ⟨_,hn.1.add (integrable_const (1:ℝ)),?_,ae_of_all _ fun w => ?_⟩
  · rw [integral_add' hn.1 (integrable_const _)]
    simpa using add_le_add_left hn.2 1
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg ((X n w)^2 - 1)]

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem FourthBound.product (h : FourthBound μ X) (h' : FourthBound μ Y)
    (hm : ∀ n, Measurable (X n)) (hm' : ∀ n, Measurable (Y n)) :
    SecondBound μ (fun n w => X n w * Y n w) := by
  obtain ⟨C,hc⟩ := h
  obtain ⟨D,hd⟩ := h'
  apply second_of_dom (fun n => (hm n).mul (hm' n)) (B := C+D)
  filter_upwards [hc,hd] with n hn hn'
  refine ⟨_,hn.1.add hn'.1,?_,ae_of_all _ fun w => ?_⟩
  · rw [integral_add' hn.1 hn'.1]
    exact add_le_add hn.2 hn'.2
  simp only [Pi.add_apply,mul_pow]
  nlinarith [sq_nonneg ((X n w)^2 - (Y n w)^2),sq_nonneg ((X n w)^2),sq_nonneg ((Y n w)^2)]

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem SecondBound.sub (h : SecondBound μ X) (h' : SecondBound μ Y)
    (hm : ∀ n, Measurable (X n)) (hm' : ∀ n, Measurable (Y n)) :
    SecondBound μ (fun n w => X n w - Y n w) := by
  obtain ⟨C,hc⟩ := h
  obtain ⟨D,hd⟩ := h'
  apply second_of_dom (fun n => (hm n).sub (hm' n)) (B := 2*(C+D))
  filter_upwards [hc,hd] with n hn hn'
  refine ⟨_,(hn.1.add hn'.1).const_mul 2,?_,ae_of_all _ fun w => ?_⟩
  · rw [integral_const_mul,integral_add' hn.1 hn'.1]
    exact mul_le_mul_of_nonneg_left (add_le_add hn.2 hn'.2) (by norm_num)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (X n w + Y n w)]

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem SecondBound.mul (h : SecondBound μ X) (hm : ∀ n, Measurable (X n))
    (hm' : ∀ n, Measurable (Y n)) {B : ℝ} (hb : ∀ n w, |Y n w| ≤ B) :
    SecondBound μ (fun n w => Y n w * X n w) := by
  obtain ⟨C,hc⟩ := h
  apply second_of_dom (fun n => (hm' n).mul (hm n)) (B := B^2*C)
  filter_upwards [hc] with n hn
  refine ⟨_,hn.1.const_mul (B^2),?_,ae_of_all _ fun w => ?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hn.2 (sq_nonneg _)
  rw [mul_pow,← sq_abs (Y n w)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb n w) 2) (sq_nonneg _)

end Kawasaki
