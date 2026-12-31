import Kawasaki.CanonicalLaw
import Kawasaki.VanishingWeight

/-! Transfer of moments and convergence in every finite moment under
an absolutely continuous change of measure with square integrable density. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P Q : Measure Ω} {F : ℕ → Ω → E} {G : Ω → E}

def SquareDensity (P Q : Measure Ω) : Prop :=
  ∃ f : Ω → ℝ≥0∞, Measurable f ∧ (∀ x, f x < ∞) ∧ MemLp (fun x => (f x).toReal) 2 P ∧
    P.withDensity f = Q

namespace SquareDensity
variable (h : SquareDensity P Q)
include h

theorem ac : Q ≪ P := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact withDensity_absolutelyContinuous _ _

theorem pull {X : Type} [MeasurableSpace X] {R S : Measure X} {u : X → Ω}
    (hu : MeasurableEmbedding u) (hp : R.map u = P) (hq : S.map u = Q) :
    SquareDensity R S := by
  obtain ⟨f,hf,ht,h₂,he⟩ := h
  refine ⟨f ∘ u,hf.comp hu.measurable,fun _ => ht _,
    h₂.comp_measurePreserving ⟨hu.measurable,hp⟩,hu.map_injective ?_⟩
  rw [Quadratic.map_density R hu.measurable hf,hp,hq,he]

theorem moments [IsFiniteMeasure P] [IsFiniteMeasure Q] (hg : AllLp P G) : AllLp Q G := by
  apply AllLp.of_pow (hg.integrable.aestronglyMeasurable.mono_ac h.ac)
  intro n
  obtain ⟨f,hf,ht,h₂,rfl⟩ := h
  rw [integrable_withDensity_iff_integrable_smul' hf (Eventually.of_forall ht)]
  exact h₂.integrable_mul (show MemLp (fun x => ‖G x‖^n) 2 P from
    (AllLp.npow (fun p hp => (hg p hp).norm) n) 2 (by norm_num))

theorem limit [IsFiniteMeasure P] (hf : ∀ n, AllLp P (F n)) (hg : AllLp P G)
    (hl : MomentLimit P F G) : MomentLimit Q F G := by
  obtain ⟨f,hf',ht,h₂,rfl⟩ := h
  intro p hp
  have h0 : 0 ≤ p := zero_le_one.trans hp
  let R (n : ℕ) (x : Ω) := ‖F n x - G x‖^p
  have hi (n : ℕ) : MemLp (R n) 2 P := by
    have hu := (hf n).sub hg
    rw [memLp_two_iff_integrable_sq (hu.norm_rpow h0).aestronglyMeasurable]
    simp only [← rpow_mul_natCast (norm_nonneg _)]
    exact hu.norm_rpow (by positivity)
  have he : Tendsto (fun n => ∫ x, R n x ^ 2 ∂P) atTop (𝓝 0) := by
    simp only [R,← rpow_mul_natCast (norm_nonneg _)]
    exact hl _ (by push_cast; linarith)
  have ht' := he.sqrt.const_mul (√(∫ x, (f x).toReal ^ 2 ∂P))
  rw [sqrt_zero,mul_zero] at ht'
  refine squeeze_zero (fun _ => integral_nonneg fun _ => by positivity) (fun n => ?_) ht'
  rw [integral_withDensity_eq_integral_toReal_smul hf' (Eventually.of_forall ht)]
  have hu := real_cauchy h₂ (hi n)
  simpa only [R,smul_eq_mul,abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)] using hu

end SquareDensity
end Kawasaki
