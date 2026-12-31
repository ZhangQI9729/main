import Kawasaki.ConvolutionVariance

/-! Finite trace in every negative Sobolev space and its integral identity. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate
variable {V : Ω → ℝ → RealMode → ℝ} {Y : ℝ → Ω → FourierL2} {u : ℝ} {k : Frequency}

theorem partial_square (x : FourierL2) (S : Finset Frequency) :
    ∑ k ∈ S, ‖x k‖^2 ≤ ‖x‖^2 := by
  simpa only [ENNReal.toReal_ofNat,rpow_two] using lp.sum_rpow_le_norm_rpow (by norm_num) x S

theorem norm_square (x : FourierL2) : ∑' k, ‖x k‖^2 = ‖x‖^2 := by
  simpa only [ENNReal.toReal_ofNat,rpow_two] using (lp.norm_rpow_eq_tsum (by norm_num) x).symm

theorem Spatial.trace_of_modes (h : Spatial P V s Y) (t : ℝ)
    (hm : ∀ k, (∫ w, ‖Y t w k‖^2 ∂P) = (1+omega k)^(-s)*freeVariance D k) :
    HasSum (fun k => (1+omega k)^(-s)*freeVariance D k)
      (∫ w, ‖Y t w‖^2 ∂P) := by
  let f k w := ‖Y t w k‖^2
  have hi (k) : Integrable (f k) P := by
    have hm : Continuous (fun x : FourierL2 => x k) :=
      (continuous_apply k).comp lp.uniformContinuous_coe.continuous
    have hl : AllLp P (fun w => Y t w k) :=
      (h.lp t).mono (hm.comp_aestronglyMeasurable (h.lp t 2 (by norm_num)).aestronglyMeasurable)
        (C := 1) (fun w => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) _ _)
    exact TimeGrid.norm_int hl _
  have hn (k w) : 0 ≤ f k w := sq_nonneg _
  have he : Summable (fun k => ∫ w, f k w ∂P) := by
    apply summable_of_sum_le (c := ∫ w, ‖Y t w‖^2 ∂P) (fun k => integral_nonneg (hn k))
    intro S
    rw [← integral_finset_sum _ (fun k _ => hi k)]
    exact integral_mono (integrable_finset_sum _ (fun k _ => hi k))
      (TimeGrid.norm_int (h.lp t) 2) fun w => partial_square (Y t w) S
  have he' : Summable (fun k => ∫ w, ‖f k w‖ ∂P) := by
    simpa only [Real.norm_of_nonneg (hn _ _)] using he
  have hh := integral_tsum_of_summable_integral_norm hi he'
  have hs : ∀ w, ∑' k, f k w = ‖Y t w‖^2 := fun w => norm_square _
  simp only [hs] at hh
  simp_rw [← hm]
  exact hh.symm ▸ he.hasSum

theorem Spatial.trace (h : Spatial P (fun w t => process ξ a d hν t w) s Y)
    (ha : 0 < a) (hd : 0 < d) (t : ℝ) :
    HasSum (fun k => (1+omega k)^(-s)*freeVariance (wickScale a d ν) k)
      (∫ w, ‖Y t w‖^2 ∂P) :=
  h.trace_of_modes t (h.second_mode ha hd t)

end Kawasaki.Convolution

