import Kawasaki.HermiteStep
import Kawasaki.RadiusGrid

/-! A deterministic bound on the full grid cutoff difference. The constant is uniform in lattice size, including the unresolved high modes. -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

open Chaos

theorem grid_radius_step (hD : 0 < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ (i : ℕ) (R : ℝ), 1 ≤ i → i ≤ R → R ≤ (i:ℝ)+1 →
    ∀ (q : ℕ), q ≤ 3 → ∀ {N : ℕ} (f : Grid N → ℝ),
    ‖gridPowerAt ρ D q false R f - gridCutWick ρ q i (smoothVariance ρ D i) f‖ ≤
      (i:ℝ)^(-(1/4):ℝ) * (L * (1+‖extendField h (-(1/12)) f‖)^3) := by
  obtain ⟨A,_,ha⟩ := h.radius_little (by norm_num : (0:ℝ) < 1/12)
  obtain ⟨B,_,hb⟩ := h.variance_growth hD (by norm_num : (0:ℝ) < 1/12)
  obtain ⟨L,_,hl⟩ := h.variance_step hD
  let C := max 1 (max A (max B L))
  have hac : A ≤ C := le_max_of_le_right (le_max_left _ _)
  have hbc : B ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hlc : L ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hc : 1 ≤ C := le_max_left _ _
  have hc' : 0 < C := by linarith
  refine ⟨9*C^3,by positivity,fun i R hi hr ht q hq N f => ?_⟩
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hj : 0 < (i:ℝ) := by linarith
  let v := extendField h (-(1/12)) f
  have he (r : ℝ) (hp : 0 < r) (x) : (gridCut ρ r f x:ℂ) =
      lowPass ρ r (coeff h _ v) (gridPoint x) := by
    rw [gridCut_eq h hp,show coeff h _ v = _ from extendField_fourier h _ f]
  have hv := hl i R hi' hr ht
  rw [variance_smooth] at hv
  obtain ⟨h₁,h₂,h₃⟩ := ha i R hi' hr ht v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  rw [Pi.sub_apply,Real.norm_eq_abs]
  change |Kawasaki.H q (gridCut ρ R f x) (varianceAt ρ D false R) -
    Kawasaki.H q (gridCut ρ i f x) (smoothVariance ρ D i)| ≤ _
  apply hermite_radius_bound hq hc hi' (norm_nonneg _)
  · rw [← Real.norm_eq_abs,← Complex.norm_real,he _ (hj.trans_le hr)]
    exact ((ContinuousMap.norm_coe_le_norm _ _).trans h₂).trans (by gcongr)
  · rw [← Real.norm_eq_abs,← Complex.norm_real,he _ hj]
    exact ((ContinuousMap.norm_coe_le_norm _ _).trans h₁).trans (by gcongr)
  · exact (hb i hi).trans (by gcongr)
  · rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,he _ (hj.trans_le hr),he _ hj,
      ← ContinuousMap.sub_apply]
    exact ((ContinuousMap.norm_coe_le_norm _ _).trans h₃).trans (by gcongr)
  · exact hv.trans (by gcongr)

end Cutoff

end Kawasaki

