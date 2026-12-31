import Kawasaki.NoiseLimits

/-! Positive majorants for moment estimates. Intermediate bounds can
be combined without assuming integrability of the quantity being estimated. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    {A B C t : ℝ} {p q : ℕ}

def Upper (P : Measure Ω) (f : Ω → ℝ) (A : ℝ) :=
  ∃ g : Ω → ℝ, Integrable g P ∧ (∀ᵐ w ∂P, f w ≤ g w) ∧ (∫ w, g w ∂P) ≤ A

namespace Upper

theorem of_integral (h : Integrable f P) (hb : (∫ w, f w ∂P) ≤ A) : Upper P f A :=
  ⟨f,h,ae_of_all _ fun _ => le_rfl,hb⟩

theorem mono (h : Upper P f A) (he : ∀ᵐ w ∂P, g w ≤ f w) (ha : A ≤ B) : Upper P g B := by
  obtain ⟨v,hv,hf,hu⟩ := h
  exact ⟨v,hv,(he.and hf).mono fun _ hw => hw.1.trans hw.2,hu.trans ha⟩

theorem increase (h : Upper P f A) (ha : A ≤ B) : Upper P f B :=
  h.mono (ae_of_all _ fun _ => le_rfl) ha

theorem integral (h : Upper P f A) (hf : Integrable f P) : (∫ w, f w ∂P) ≤ A := by
  obtain ⟨v,hv,he,ha⟩ := h
  exact (integral_mono_ae hf hv he).trans ha

theorem add (h : Upper P f A) (k : Upper P g B) : Upper P (fun w => f w + g w) (A+B) := by
  obtain ⟨v,hv,he,ha⟩ := h
  obtain ⟨u,hu,hg,hb⟩ := k
  exact ⟨_,hv.add hu,(he.and hg).mono fun _ hw => add_le_add hw.1 hw.2,by
    simp only [Pi.add_apply, integral_add hv hu]; exact add_le_add ha hb⟩

theorem scale (h : Upper P f A) (ht : 0 ≤ t) : Upper P (fun w => t*f w) (t*A) := by
  obtain ⟨v,hv,he,ha⟩ := h
  exact ⟨_,hv.const_mul t,he.mono (fun _ hw => mul_le_mul_of_nonneg_left hw ht),
    by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ha ht⟩

theorem const [IsProbabilityMeasure P] (C : ℝ) : Upper P (fun _ => C) C :=
  of_integral (integrable_const _) (by simp)

theorem sum {ι : Type} (s : Finset ι) {F : ι → Ω → ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Upper P (F i) (b i)) : Upper P (fun w => ∑ i ∈ s, F i w) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact of_integral (integrable_zero _ _ _) (by simp)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem add_pow (hf : Upper P (fun w => |f w|^p) A) (hg : Upper P (fun w => |g w|^p) B) :
    Upper P (fun w => |f w + g w|^p) (2^p*(A+B)) := by
  apply ((hf.add hg).scale (by positivity : (0:ℝ) ≤ 2^p)).mono _ le_rfl
  exact ae_of_all _ fun w => (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) p).trans
    (pair_power (abs_nonneg _) (abs_nonneg _) _)

theorem mul_pow (hf : Upper P (fun w => |f w|^(2*p)) A)
    (hg : Upper P (fun w => |g w|^(2*p)) B) (ht : 0 < t) :
    Upper P (fun w => |f w * g w|^p) (t*A+t⁻¹*B) := by
  apply ((hf.scale ht.le).add (hg.scale (inv_pos.mpr ht).le)).mono _ le_rfl
  refine ae_of_all _ fun w => ?_
  simp only [abs_mul,_root_.mul_pow,pow_mul']
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne',one_mul]
  nlinarith [sq_nonneg (t*|f w|^p-|g w|^p)]

theorem lower [IsProbabilityMeasure P] (hf : Upper P (fun w => |f w|^p) A) (hp : q ≤ p) :
    Upper P (fun w => |f w|^q) (1+A) := by
  apply ((const 1).add hf).mono _ le_rfl
  refine ae_of_all _ fun w => ?_
  rcases le_total |f w| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ h hp).trans (le_add_of_nonneg_left zero_le_one)

end Upper
end Kawasaki.Auxiliary
