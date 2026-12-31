import Kawasaki.RadiusGridStep

/-! Uniform estimate on the torus for all smooth real cutoff radii in a unit interval. -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

open Chaos



theorem radius_cont_step (hD : 0 < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ (i : ℕ) (R : ℝ), 1 ≤ i → i ≤ R → R ≤ (i:ℝ)+1 →
    ∀ (q : ℕ), q ≤ 3 → ∀ (v : Little h (-(1/12))), RealSpectrum (coeff h _ v) →
    ‖polynomialAt ρ D q false R (coeff h _ v) - polynomialAt ρ D q false i (coeff h _ v)‖ ≤
      (i:ℝ)^(-(1/4):ℝ) * (L * (1+‖v‖)^3) := by
  obtain ⟨A,_,ha⟩ := h.radius_little (by norm_num : (0:ℝ) < 1/12)
  obtain ⟨B,_,hb⟩ := h.variance_growth hD (by norm_num : (0:ℝ) < 1/12)
  obtain ⟨L,_,hl⟩ := h.variance_step hD
  let C := max 1 (max A (max B L))
  have hac : A ≤ C := le_max_of_le_right (le_max_left _ _)
  have hbc : B ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hlc : L ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hc : 1 ≤ C := le_max_left _ _
  have hc' : 0 < C := by linarith
  refine ⟨9*C^3,by positivity,fun i R hi hr ht q hq v hv0 => ?_⟩
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hj : 0 < (i:ℝ) := by linarith
  have hv := hl i R hi' hr ht
  rw [variance_smooth] at hv
  obtain ⟨h₁,h₂,h₃⟩ := ha i R hi' hr ht v
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  let f (r : ℝ) := (lowPass ρ r (coeff h _ v) x).re
  have he (r : ℝ) : (f r:ℂ) = lowPass ρ r (coeff h _ v) x :=
    (hv0.cut h r).real _ _
  rw [ContinuousMap.sub_apply,polynomialAt,polynomialAt,cutAt_smooth,cutAt_smooth,
    ← hermiteT_real (he R),← hermiteT_real (he i),← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,variance_smooth]
  apply hermite_radius_bound hq hc hi' (norm_nonneg _)
  · rw [← Real.norm_eq_abs,← Complex.norm_real,he R]
    exact ((ContinuousMap.norm_coe_le_norm _ _).trans h₂).trans (by gcongr)
  · rw [← Real.norm_eq_abs,← Complex.norm_real,he i]
    exact ((ContinuousMap.norm_coe_le_norm _ _).trans h₁).trans (by gcongr)
  · exact (hb i hi).trans (by gcongr)
  · rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,he R,he i,
      ← ContinuousMap.sub_apply]
    exact ((ContinuousMap.norm_coe_le_norm _ _).trans h₃).trans (by gcongr)
  · exact hv.trans (by gcongr)

end Cutoff

end Kawasaki

