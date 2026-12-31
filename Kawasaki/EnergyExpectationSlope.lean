import Kawasaki.EnergyItoChange

/-! Pass a possibly one-sided derivative through expectation using only a bound on the difference quotient. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S A : Ω → ℝ} {K t u x y : ℝ}
variable {D : Set ℝ} {F : ℝ → Ω → ℝ} {G : Ω → ℝ} {L : ℝ}


theorem dominated_slope (hD : (0:ℝ) ∉ D) [NeBot (𝓝[D] (0:ℝ))]
    (hi : ∀ t, Integrable (F t) P) (hb : Integrable A P)
    (hl : ∀ᵐ w ∂P, ∀ t : ℝ, |t| ≤ 1 → |F t w - F 0 w| ≤ |t| * A w)
    (hd : ∀ᵐ w ∂P, HasDerivWithinAt (fun t => F t w) (G w) D 0) :
    Integrable G P ∧ HasDerivWithinAt (fun t => ∫ w, F t w ∂P) (∫ w, G w ∂P) D 0 := by
  let V (t : ℝ) (w : Ω) := _root_.slope (fun s => F s w) 0 t
  have ht : ∀ᵐ w ∂P, Tendsto (fun t => V t w) (𝓝[D] 0) (𝓝 (G w)) :=
    hd.mono fun _ h => (hasDerivWithinAt_iff_tendsto_slope' hD).mp h
  have hm (t) : Integrable (V t) P := by
    simp only [V,slope_def_field,sub_zero]
    exact ((hi t).sub (hi 0)).div_const _
  have hn : ∀ᶠ t : ℝ in 𝓝[D] 0, t ≠ 0 ∧ |t| ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)] with t h hu
    exact ⟨fun e => hD (e ▸ h),abs_le.mpr ⟨hu.1.le,hu.2.le⟩⟩
  have hu (w) (hw : ∀ t : ℝ, |t| ≤ 1 → |F t w - F 0 w| ≤ |t| * A w)
      (t : ℝ) (h : t ≠ 0 ∧ |t| ≤ 1) : ‖V t w‖ ≤ A w := by
    unfold V
    rw [slope_def_field,sub_zero,Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr h.1),
      mul_comm]
    exact hw t h.2
  have hs := aestronglyMeasurable_of_tendsto_ae _ (fun t => (hm t).aestronglyMeasurable) ht
  constructor
  · refine hb.mono' hs ?_
    filter_upwards [hl,ht] with w hw he
    exact le_of_tendsto he.norm (hn.mono (hu w hw))
  apply (hasDerivWithinAt_iff_tendsto_slope' hD).mpr
  have he := tendsto_integral_filter_of_dominated_convergence A
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (hn.mono fun t hh => hl.mono fun w hw => hu w hw t hh) hb ht
  refine he.congr fun t => ?_
  simp only [V,slope_def_field,integral_div,integral_sub (hi t) (hi 0)]

end Kawasaki.Energy

