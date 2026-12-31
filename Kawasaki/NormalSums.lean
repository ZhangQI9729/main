import Kawasaki.NormalCoordinates
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Product factorization for finite Gaussian sums and construction
of a free isonormal process on any real Hilbert space. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open ProbabilityTheory

omit [IsProbabilityMeasure P] in
theorem lp_sum_rep (Y : ι → Lp ℝ 2 P) (f : ι → W → ℝ)
    (h : ∀ i, ∀ᵐ w ∂P, Y i w = f i w) (S : Finset ι) (c : ι → ℝ) :
    ∀ᵐ w ∂P, (∑ i ∈ S, c i • Y i : Lp ℝ 2 P) w = ∑ i ∈ S, c i * f i w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ _ _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ih,h i,Lp.coeFn_add (c i • Y i) (∑ j ∈ S, c j • Y j),
      Lp.coeFn_smul (c i) (Y i)] with w hw hw' ha hs
    rw [ha,Pi.add_apply,hw,hs,Pi.smul_apply,smul_eq_mul,hw',Finset.sum_insert hi]

theorem wave_sum (S : Finset ι) (f : ι → ℝ) :
    charWave (∑ i ∈ S, f i) = ∏ i ∈ S, charWave (f i) := by
  simp only [charWave,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

namespace NormalCoordinates

theorem transform (i : ι) (u : ℝ) :
    (∫ w, charWave (u*w i) ∂law ι) = Complex.exp (-((u^2:ℝ):ℂ)/2) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) u
  rw [charFun_apply_real,← (eval i).map_eq,integral_map (eval i).measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((u:ℂ)*x*Complex.I)) _)] at h
  simpa [charWave,neg_div] using h

theorem factor (S : Finset ι) (c : ι → ℝ) :
    (∫ w, ∏ i ∈ S, charWave (c i*w i) ∂law ι) =
      ∏ i ∈ S, ∫ w, charWave (c i*w i) ∂law ι := by
  have h := (iIndepFun_iff_finset.mp (independent ι) S).integral_fun_prod_comp
    (f := fun (i : S) (x : ℝ) => charWave (c i.val*x))
    (fun i => (eval i.val).measurable.aemeasurable)
    (fun i => (charWave_cont.comp (continuous_const (y := c i.val) |>.mul continuous_id)).aestronglyMeasurable)
  rw [← Finset.prod_attach S (fun i => ∫ w, charWave (c i*w i) ∂law ι)]
  refine Eq.trans ?_ h
  exact integral_congr_ae (ae_of_all _ fun w =>
    (Finset.prod_attach S (fun i => charWave (c i*w i))).symm)

theorem normal (S : Finset ι) (c : ι → ℝ) :
    NormalWave (∑ i ∈ S, c i • coord i) := by
  have he := lp_sum_rep coord (fun i w => w i) coord_eq S c
  rw [NormalWave,transformOne,← real_inner_self_eq_norm_sq,(orthogonal ι).inner_sum]
  rw [integral_congr_ae (show (fun w => charWave ((∑ i ∈ S, c i • coord i : Lp ℝ 2 (law ι)) w))
      =ᵐ[law ι] (fun w => ∏ i ∈ S, charWave (c i*w i)) by
        filter_upwards [he] with w hw; rw [hw,wave_sum]),factor]
  simp only [transform,Complex.ofReal_sum,← Finset.sum_neg_distrib,
    Finset.sum_div,Complex.exp_sum,starRingEnd_apply,star_trivial,sq]

theorem exists_isonormal (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : ∃ s : Set E, Nonempty (Isonormal (law s) E) := by
  classical
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℝ E
  have he (i j : s) : inner ℝ (b i) (b j) = inner ℝ (coord i) (coord j) :=
    (orthonormal_iff_ite.mp b.orthonormal i j).trans
      (orthonormal_iff_ite.mp (orthogonal s) i j).symm
  obtain ⟨ξ,_⟩ := Isonormal.of_gram he b.dense_span normal
  exact ⟨s,⟨ξ⟩⟩

end NormalCoordinates
end Kawasaki
