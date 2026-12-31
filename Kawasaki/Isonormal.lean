import Kawasaki.NormalWave
import Kawasaki.GramGraph

/-! Isonormal Gaussian processes on a real Hilbert space. A linear
isometry plus Gaussianity of every one-dimensional image gives the
full covariance and all joint Gaussian laws. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open ProbabilityTheory Submodule

structure Isonormal (P : Measure W) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  action : E →ₗᵢ[ℝ] Lp ℝ 2 P
  normal : ∀ x, NormalWave (action x)

namespace Isonormal

theorem gaussian (ξ : Isonormal P E) (x : E) :
    P.map (ξ.action x) = gaussianReal 0 (‖x‖^2).toNNReal := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_gaussianReal,Real.coe_toNNReal _ (sq_nonneg _),charFun_apply_real,
    integral_map (Lp.stronglyMeasurable _).measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℝ => Complex.exp ((u:ℂ)*z*Complex.I)) _)]
  have h := ξ.normal (u • x)
  unfold NormalWave transformOne at h
  rw [map_smul,norm_smul,LinearIsometry.norm_map,mul_pow,Real.norm_eq_abs,sq_abs] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul u (ξ.action x)] with w hw
    simp only [charWave,hw,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  · push_cast; congr 1; ring

omit [IsProbabilityMeasure P] in
theorem covariance (ξ : Isonormal P E) (x y : E) :
    (∫ w, ξ.action x w * ξ.action y w ∂P) = inner ℝ x y := by
  rw [← random_inner,LinearIsometry.inner_map_map]

theorem of_gram [CompleteSpace E] {x : ι → E} {Y : ι → Lp ℝ 2 P}
    (h : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (Y i) (Y j))
    (hd : (span ℝ (range x)).topologicalClosure = ⊤)
    (hg : ∀ (S : Finset ι) (c : ι → ℝ), NormalWave (∑ i ∈ S, c i • Y i)) :
    ∃ ξ : Isonormal P E, ∀ i, ξ.action (x i) = Y i := by
  obtain ⟨f,hf⟩ := Gram.isometry h hd
  refine ⟨⟨f,?_⟩,hf⟩
  intro z
  have hz : z ∈ closure (↑(span ℝ (range x)) : Set E) := by
    rw [← Submodule.topologicalClosure_coe,hd]; trivial
  have he : (↑(span ℝ (range x)) : Set E) ⊆ f ⁻¹' {X | NormalWave X} := by
    intro u hu
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
    change NormalWave (f _)
    simp only [Finsupp.sum,map_sum,map_smul,hf]
    exact hg c.support c
  exact closure_minimal he (normal_closed.preimage f.continuous) hz

end Isonormal
end Kawasaki
