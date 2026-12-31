import Kawasaki.TimeGridNorm

/-! Summability and a quantitative expectation bound for the positive series of grid increments. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → C(Window T,E)}
    {hT : 0 < T} {A B : ℝ}

theorem positive_series {g : ℕ → Ω → ℝ}
    (hi : ∀ j, Integrable (g j) P) (hn : ∀ j w, 0 ≤ g j w)
    (hb : ∀ j, (∫ w, g j w ∂P) ≤ B*((2:ℝ)⁻¹)^j) :
    (∀ᵐ w ∂P, Summable (fun j => g j w)) ∧
    Integrable (fun w => ∑' j, g j w) P ∧
    (∫ w, ∑' j, g j w ∂P) ≤ B*2 := by
  have hh := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (by norm_num)).mul_left B
  have hs : Summable (fun j => ∫ w, g j w ∂P) :=
    hh.summable.of_nonneg_of_le (fun j => integral_nonneg (hn j)) hb
  have hm (j) := (hi j).aemeasurable.ennreal_ofReal
  have he : ∫⁻ w, ∑' j, ENNReal.ofReal (g j w) ∂P ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (hn _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (hn j)) hs]
    exact ENNReal.ofReal_ne_top
  have ha : ∀ᵐ w ∂P, Summable fun j => g j w := by
    filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) he] with w hw
    simpa only [ENNReal.toReal_ofReal (hn _ _)] using ENNReal.summable_toReal hw.ne
  refine ⟨ha,?_,?_⟩
  · apply (integrable_toReal_of_lintegral_ne_top (AEMeasurable.ennreal_tsum hm) he).congr
    filter_upwards [ha] with w hw
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hn j w) hw,
      ENNReal.toReal_ofReal (tsum_nonneg (fun j => hn j w))]
  have hs' : Summable fun j => ∫ w, ‖g j w‖ ∂P := by
    simpa only [Real.norm_of_nonneg (hn _ _)] using hs
  rw [← integral_tsum_of_summable_integral_norm hi hs']
  apply (hs.tsum_le_tsum hb hh.summable).trans_eq
  rw [hh.tsum_eq]
  norm_num

theorem moment_grid (hK : 0 < K) (hp : 0 < p)
    (hm : AEStronglyMeasurable F P)
    (hi : Integrable (fun w => initial hT K p (F w)) P)
    (hi' : (∫ w, initial hT K p (F w) ∂P) ≤ A)
    (hu : ∀ j, Integrable (fun w => change hT K p j (F w)) P ∧
      (∫ w, change hT K p j (F w) ∂P) ≤ B*((2:ℝ)⁻¹)^j) :
    Integrable (fun w => ‖F w‖^p) P ∧ (∫ w, ‖F w‖^p ∂P) ≤ 3^p*(A+B*2) := by
  obtain ⟨ha,ht,hb⟩ := positive_series (fun j => (hu j).1)
    (fun _ _ => change_nn _ _ _ _ _) (fun j => (hu j).2)
  have hl := (hi.add ht).const_mul ((3:ℝ)^p)
  simp only [Pi.add_apply] at hl
  have hv := ha.mono fun w hw => norm_pow_le hK hp hw
  have he : Integrable (fun w => ‖F w‖^p) P := hl.mono' (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable
    (hv.mono fun w hw => by rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖F w‖^p)]; exact hw)
  refine ⟨he,(integral_mono_ae he hl hv).trans ?_⟩
  rw [integral_const_mul,integral_add hi ht]
  exact mul_le_mul_of_nonneg_left (add_le_add hi' hb) (by positivity)

end Kawasaki.TimeGrid

