import Kawasaki.GibbsIntegrability

/-! The quartic tilt defines exactly one probability measure. The
definition is independent of the representative of the fourth energy. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos RealMode
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {N m p J l n : ℕ}

variable {Γ : Measure Spectrum} {Φ Ψ : ProbabilityMeasure Spectrum}
  {V U : Spectrum → ℝ} {Z W : ℝ}

theorem normalizable [IsProbabilityMeasure Γ] (hV : Measurable V)
    (hi : Integrable (fun u => exp (V u)) Γ) :
    ∃ Φ Z, Normalized Γ Φ V Z := by
  let z := ∫ u, exp (V u) ∂Γ
  have hz : 0 < z := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hi).mpr
    simp [Function.support,exp_ne_zero]
  have hp : IsProbabilityMeasure (Γ.withDensity (densityFn V z)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    unfold densityFn
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const z)
        (Eventually.of_forall fun u => (div_pos (exp_pos _) hz).le),
      integral_div,show (∫ u, exp (V u) ∂Γ) = z from rfl,div_self hz.ne',ENNReal.ofReal_one]
  exact ⟨⟨_,hp⟩,z,hV,hz,hi,rfl,rfl⟩

theorem Normalized.unique (h : Normalized Γ Φ V Z) (g : Normalized Γ Ψ U W)
    (hu : V =ᵐ[Γ] U) : Φ = Ψ := by
  have he : Z = W := h.mass.symm.trans ((integral_congr_ae
    (hu.mono fun x e => congrArg exp e)).trans g.mass)
  apply ProbabilityMeasure.toMeasure_injective
  rw [← h.law,← g.law,he]
  apply withDensity_congr_ae
  filter_upwards [hu] with x hx
  simp only [densityFn,hx]

theorem Normalized.ac (h : Normalized Γ Φ V Z) : (Φ : Measure _) ≪ Γ :=
  h.law ▸ withDensity_absolutelyContinuous Γ (densityFn V Z)

theorem Normalized.ac_rev (h : Normalized Γ Φ V Z) : Γ ≪ (Φ : Measure _) := by
  rw [← h.law]
  apply Measure.ae_le_iff_absolutelyContinuous.mp
  intro s hs
  exact ((ae_withDensity_iff (density_meas h.measurable Z)).mp hs).mono fun u hu =>
    hu (ENNReal.ofReal_ne_zero_iff.mpr (div_pos (exp_pos _) h.positive))

theorem Canonical.unique (h : Canonical M a d ν A χ Φ) (g : Canonical M a d ν A χ Ψ) :
    Φ = Ψ := by
  obtain ⟨_,E,Z,he,hz⟩ := h
  obtain ⟨_,F,W,hf,hw⟩ := g
  apply hz.unique hw
  by_cases hc : χ = 0
  · exact Eventually.of_forall fun x => by simp [potential,hc]
  filter_upwards [(he hc).agrees (hf hc)] with x hx
  simp only [potential,hx]

theorem Canonical.ac (h : Canonical M a d ν A χ Φ) :
    (Φ : Measure _) ≪ reference M (wickScale a d ν) := by
  obtain ⟨_,_,_,_,hz⟩ := h
  exact hz.ac

theorem canonical_critical (H : Cutoff ρ) (M A : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (hχ : 0 < χ) : ∃! Φ, Canonical M a d ν A χ Φ := by
  have hD := scale_pos ha hd hν
  obtain ⟨E,hE,_⟩ := energy_exists H M hD le_rfl
  have hm : Measurable (potential M a d ν A χ E) :=
    (measurable_const.mul (energy_meas _ _)).sub (measurable_const.mul hE.1)
  obtain ⟨Φ,Z,hz⟩ := normalizable hm (potential_moments H ha hd hν hχ A hE).integrable
  have hf : Canonical M a d ν A χ Φ :=
    ⟨⟨energy_meas _ _,sharp_limit hD M⟩,E,Z,fun _ => hE,hz⟩
  exact ⟨Φ,hf,fun _ g => g.unique hf⟩

end Kawasaki.Wick
