import Kawasaki.EnergyTilt

/-! Composing weighted laws with independent innovations. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {D E : Type} [MeasurableSpace D] [MeasurableSpace E]
    {X Y : W → D} {L : W → ℝ≥0∞} {Z : W → E} {ν : Measure E}

def Weighted (P : Measure W) (X Y : W → D) (L : W → ℝ≥0∞) :=
  ∀ f : D → ℝ≥0∞, Measurable f → (∫⁻ w, L w * f (Y w) ∂P) = ∫⁻ w, f (X w) ∂P

theorem Weighted.map (h : Weighted P X Y L) {g : D → E} (hg : Measurable g) :
    Weighted P (g ∘ X) (g ∘ Y) L :=
  fun _ hf => h _ (hf.comp hg)

theorem weighted_id (P : Measure W) : Weighted P id id (fun _ => 1) :=
  fun _ _ => by simp

theorem Weighted.unit (h : Weighted P X Y L) [IsProbabilityMeasure P] :
    (∫⁻ w, L w ∂P) = 1 := by simpa using h (fun _ => 1) measurable_const

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

theorem joint_average (h : ConditionalLaw P (𝓕 s) Z ν) (hx : Measurable[𝓕 s] X)
    {f : D × E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f (X w,Z w) ∂P) = ∫⁻ w, ∫⁻ z, f (X w,z) ∂ν ∂P := by
  have hi : IndepFun X Z P := indep_of_indep_of_le_left h.indep hx.comap_le
  have hm := hx.mono (𝓕.le s) le_rfl
  have he := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable h.meas.aemeasurable).mp hi
  rw [h.law] at he
  rw [← lintegral_map hf (hm.prodMk h.meas),he,lintegral_prod _ hf.aemeasurable,
    lintegral_map hf.lintegral_prod_right' hm]

theorem Weighted.append {g : E → E} {l : E → ℝ≥0∞}
    (h : Weighted P X Y L) (hz : ConditionalLaw P (𝓕 s) Z ν)
    (hx : Measurable[𝓕 s] X) (hy : Measurable[𝓕 s] Y) (hL : Measurable[𝓕 s] L)
    (hg : Measurable g) (hl : Measurable l) (he : Weighted ν id g l) :
    Weighted P (fun w => (X w,Z w)) (fun w => (Y w,g (Z w))) (fun w => L w * l (Z w)) := by
  intro f hf
  let F (p : (D × ℝ≥0∞) × E) := p.1.2 * l p.2 * f (p.1.1,g p.2)
  have hm : Measurable F := (measurable_fst.snd.mul (hl.comp measurable_snd)).mul
    (hf.comp (measurable_fst.fst.prodMk (hg.comp measurable_snd)))
  refine (joint_average hz (hy.prodMk hL) hm).trans
    (Eq.trans ?_ ((h _ hf.lintegral_prod_right').trans (joint_average hz hx hf).symm))
  apply lintegral_congr
  intro w
  have hf' : Measurable (fun z => f (Y w,z)) := hf.comp measurable_prodMk_left
  simp only [F,mul_assoc]
  erw [lintegral_const_mul _ (hl.mul (hf'.comp hg))]
  exact congrArg (L w * ·) (he _ hf')

end Kawasaki.Energy

