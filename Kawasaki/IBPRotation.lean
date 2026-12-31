import Kawasaki.GaussianAC

/-! The cylinder IBP and its weighted second-moment bound alone imply absolute continuity on modes. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Reversal
open RealMode Chaos
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {X : W → Modes} {g : RealMode → W → ℝ} {D M : ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ}

def CylinderIBP (P : Measure W) (X : W → Modes) (D : ℝ) (g : RealMode → W → ℝ) :=
  ∀ (S : Finset RealMode) (i : S) (f : (S → ℝ) → ℝ) (K : ℝ), ContDiff ℝ ∞ f →
    Test f K → (∫ z, derivative (fun i : S => i.val) i f (X z) ∂P) =
    ∫ z, (X z i / weight D i + g i z) * f (X z ∘ fun i : S => i.val) ∂P

theorem CylinderIBP.absolute (h : CylinderIBP P X D g)
    (hD : 0 < D) (hx : Measurable X) (he : ∀ i, MemLp (fun w => X w i) 2 P)
    (hg : ∀ i, MemLp (g i) 2 P)
    (hf : Summable (fun i => weight D i * ∫ z, g i z ^ 2 ∂P)) :
    P.map X ≪ Quadratic.product (weight D) := by
  let G (i) := (hg i).aestronglyMeasurable.mk (g i)
  have hg' (i) : Measurable (G i) := (hg i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he' (i) : g i =ᵐ[P] G i := (hg i).aestronglyMeasurable.ae_eq_mk
  have hG (i) := (hg i).ae_eq (he' i)
  have hf' : Summable (fun i => weight D i * ∫ z, G i z ^ 2 ∂P) :=
    hf.congr fun i => congrArg (_ * ·) (integral_congr_ae ((he' i).pow_const _))
  apply stein_ac (RealMode.weight_pos hD) hx _ hf'
  intro S
  have hX := S.measurable_restrict.comp hx
  refine ⟨fun i => RealMode.weight_pos hD i,hX,fun i => hg' i,fun i => he i,fun i => hG i,?_⟩
  intro θ i
  have hi := (he i).integrable (by norm_num)
  have hj := (hG i).integrable (by norm_num)
  let F w := X w i / weight D i + G i w
  have hs : Integrable F P := (hi.div_const _).add hj
  apply split_score hX (RealMode.weight_pos hD i) hi hj (S := F) (fun z => rfl)
  apply trig_identity hX hs
  · have h₁ := h S i _ _ (by unfold trig; fun_prop) (cos_test θ)
    simp only [trig_derivative hasDerivAt_cos θ _ (Subtype.val_injective (p := (· ∈ S)))] at h₁
    refine h₁.trans (integral_congr_ae ?_)
    filter_upwards [he' i] with w hw
    unfold F
    rw [hw]
    rfl
  · have h₁ := h S i _ _ (by unfold trig; fun_prop) (sin_test θ)
    simp only [trig_derivative hasDerivAt_sin θ _ (Subtype.val_injective (p := (· ∈ S)))] at h₁
    refine h₁.trans (integral_congr_ae ?_)
    filter_upwards [he' i] with w hw
    unfold F
    rw [hw]
    rfl

end Kawasaki.Reversal

