import Kawasaki.SquareDensity
import Kawasaki.GaussianWick
import Kawasaki.WickTransfer

/-! §7, l:gibbs-integrability. Both Wick approximations converge in
every finite moment for the normalized Gibbs measure. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos RealMode
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {N m p J l n : ℕ}

variable {H : Cutoff ρ} {μ γ : Measure (Little H (-1))} {Φ : ProbabilityMeasure Spectrum}

theorem Canonical.density (h : Canonical M a d ν A χ Φ) (H : Cutoff ρ) (ha : 0 < a)
    (hd : 0 < d) (hν : 0 < ν) (hχ : 0 < χ) :
    ∃ f : Spectrum → ℝ≥0∞, Measurable f ∧ (∀ x, f x < ∞) ∧
      AllLp (reference M (wickScale a d ν)) (fun x => (f x).toReal) ∧
      (reference M (wickScale a d ν)).withDensity f = Φ.toMeasure := by
  obtain ⟨_,E,Z,he,hz⟩ := h
  refine ⟨_,density_meas hz.measurable _,fun _ => ENNReal.ofReal_lt_top,?_,hz.law⟩
  have h₁ := potential_moments H ha hd hν hχ A (he hχ.ne')
  simp only [densityFn,ENNReal.toReal_ofReal (mul_pos (exp_pos _) (inv_pos.mpr hz.positive)).le,div_eq_mul_inv]
  exact h₁.mul (AllLp.const _)

theorem Canonical.square (h : Canonical M a d ν A χ Φ) (H : Cutoff ρ) (ha : 0 < a)
    (hd : 0 < d) (hν : 0 < ν) (hχ : 0 < χ) :
    SquareDensity (reference M (wickScale a d ν)) Φ.toMeasure := by
  obtain ⟨f,hf,ht,hm,he⟩ := h.density H ha hd hν hχ
  exact ⟨f,hf,ht,hm _ (by norm_num),he⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]

theorem GaussianWick.transfer {U : Little H (-1) → Spectrum} (h : GaussianWick γ D m U)
    (hr : MeasurePreserving (Kawasaki.coeff H (-1)) γ (reference M D))
    (hf : SquareDensity γ μ) : GaussianWick μ D m U := by
  refine ⟨h.1,fun s hs => ?_⟩
  obtain ⟨W,hw,he,hc⟩ := h.2 s hs
  have hl (b : Bool) := hf.limit (cutoff_lp hr s m b) hw.moments (hc b)
  have hs' : TwoCutoffs H s D m false = wickField H (-1) (-s) D m :=
    funext fun J => funext fun x => smooth_power H _ _ _ _ J x
  refine ⟨W,⟨hw.meas,hf.moments hw.moments,hs' ▸ hl false,
    inMeasure_of_ac hf.ac (fun J => (wickField_cont _ _ _ _ _ _).measurable.aestronglyMeasurable)
      hw.prob⟩,he,hl⟩

theorem canonical_wick (h : Canonical M a d ν A χ Φ) (ha : 0 < a)
    (hd : 0 < d) (hν : 0 < ν) (hχ : 0 < χ)
    (hμ : MeasurePreserving (Kawasaki.coeff H (-1)) μ Φ.toMeasure) :
    AllLp μ id ∧ (∀ s m b J, AllLp μ (TwoCutoffs H s (wickScale a d ν) m b J)) ∧
      ∀ m ≤ 4, ∃ U, GaussianWick μ (wickScale a d ν) m U := by
  obtain ⟨_,γ,hg,hr,hW⟩ := gaussian_wick H M (scale_pos ha hd hν)
  have hf := (h.square H ha hd hν hχ).pull (coeff_embedding H (-1)) hr.map_eq hμ.map_eq
  refine ⟨hf.moments hg,fun s m b J => hf.moments (cutoff_lp hr s m b J),fun m hm => ?_⟩
  obtain ⟨U,hU⟩ := hW m hm
  exact ⟨U,hU.transfer hr hf⟩

variable {Ω L : Type} [MeasurableSpace Ω] [MeasurableSpace L] {P : Measure Ω} [IsFiniteMeasure P]
    {τ : Measure L} [IsFiniteMeasure τ] {X : Ω × L → Little H (-1)}

theorem GaussianWick.time {U : Little H (-1) → Spectrum} (h : GaussianWick μ D m U)
    (hr : ∀ b J, AllLp μ (TwoCutoffs H s D m b J)) (hs : 0 < s)
    (hx : Measurable X) (hl : ∀ᵐ t ∂τ, P.map (fun w => X (w,t)) = μ) :
    ∃ W : Little H (-1) → Little H (-s), WickVersion μ D m W ∧
      (∀ x, Kawasaki.coeff H (-s) (W x) = U x) ∧
      ∀ b, MomentLimit μ (TwoCutoffs H s D m b) W ∧
        MomentLimit (P.prod τ) (fun J => TwoCutoffs H s D m b J ∘ X) (W ∘ X) := by
  obtain ⟨W,hw,he,hc⟩ := h.2 s hs
  refine ⟨W,hw,he,fun b => ⟨hc b,?_⟩⟩
  intro p hp
  have ht := (hc b p hp).const_mul (τ.real univ)
  rw [mul_zero] at ht
  apply ht.congr
  intro J
  obtain ⟨hi,hi'⟩ := marginal_integral hx hl
    (((cutoff_meas H s D m b J).sub hw.meas).norm.pow_const p)
    (((hr b J).sub hw.moments).norm_rpow (zero_le_one.trans hp))
  exact hi'.symm.trans (integral_prod _ hi).symm

end Kawasaki.Wick
