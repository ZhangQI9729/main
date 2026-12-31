import Kawasaki.GaussianSquares

/-! Square summability of variances implies unconditional L² convergence
of the centered quadratic energy. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Quadratic
variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r v w p q C c : ℝ} {a d ν A M : ℝ}
variable {u : ι → ℝ} {S : Finset ι}

theorem orthogonal_series {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (z : ι → E) (h : ∀ {i j}, i ≠ j → inner ℝ (z i) (z j) = 0)
    (hs : Summable (fun i => ‖z i‖^2)) : Summable z := by
  classical
  rw [summable_iff_vanishing]
  intro V hV
  obtain ⟨ε,hε,hV'⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨S,hS⟩ := summable_iff_vanishing.mp hs _
    (Metric.ball_mem_nhds (0:ℝ) (by positivity : 0 < ε^2))
  refine ⟨S,fun T hT => hV' ?_⟩
  have he : ‖∑ i ∈ T, z i‖^2 = ∑ i ∈ T, ‖z i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi,real_inner_self_eq_norm_sq]
    exact fun j _ hj => h (Ne.symm hj)
  have hh := hS T hT
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hh
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (he.trans_lt ((le_abs_self _).trans_lt hh))

theorem term_summable (hs : Summable (fun i => u i^2)) (hu : ∀ i, 0 < u i) :
    Summable (term u) := by
  apply orthogonal_series (term u) (fun hij => term_orthogonal hu hij)
  simp_rw [term_norm (hu _)]
  exact hs.mul_right _

def squareLimit (u : ι → ℝ) := ∑' i, term u i

theorem square_ae (u : ι → ℝ) (S : Finset ι) :
    ⇑(∑ i ∈ S, term u i) =ᵐ[product u] square u S := by
  simpa only [one_smul,one_mul,square] using
    lp_sum_rep (term u) (fun i x => x i^2-u i) (term_eq u) S (fun _ => 1)

theorem square_tendsto (hs : Summable (fun i => u i^2)) (hu : ∀ i, 0 < u i)
    {s : ℕ → Finset ι} (ht : Tendsto s atTop atTop) :
    TendstoInMeasure (product u) (fun n => square u (s n)) atTop (squareLimit u) := by
  have hl : Tendsto (fun n => ∑ i ∈ s n, term u i) atTop (𝓝 (squareLimit u)) :=
    (term_summable hs hu).hasSum.comp ht
  exact (tendstoInMeasure_of_tendsto_Lp hl).congr (fun _ => square_ae u _) .rfl

theorem density (hs : Summable (fun i => u i^2)) (hu : ∀ i, 0 < u i)
    (hc : 0 < c) (hr : ∀ i, c ≤ 1-r*u i)
    {s : ℕ → Finset ι} (ht : Tendsto s atTop atTop) :
    (product u).withDensity (fun x => ENNReal.ofReal (limitDensity u r (squareLimit u) x)) =
      product (shifted u r) :=
  product_tilt hs hu hc hr ht (Lp.stronglyMeasurable _).measurable (square_tendsto hs hu ht)

end Kawasaki.Quadratic
