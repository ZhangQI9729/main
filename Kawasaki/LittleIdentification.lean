import Kawasaki.LittleCoords
import Kawasaki.Coordinates

/-! §2, lem:fourier-borel. The coefficient sequence determines a member of
the completed space. Its inverse on the image and the image are measurable. -/
open MeasureTheory Filter Finset Real
open scoped Topology
noncomputable section
namespace Kawasaki

theorem trigSum_cont (S : Finset Frequency) : Continuous (trigSum S) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

theorem block_cont (ρ : Plane → ℝ) (j : ℕ) : Continuous (block ρ j) := by
  unfold block
  exact (trigSum_cont _).comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))

variable {ρ : Plane → ℝ} (h : Cutoff ρ) (s : ℝ)

theorem piece_eq (j : ℕ) (v : Little h s) :
    piece h s j v = (dyadicWeight s j : ℂ) • block ρ j (coeff h s v) := by
  obtain ⟨S,u,hcov,ht⟩ := dense_poly h s v
  have hu : Tendsto u atTop (𝓝 (coeff h s v)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    exact (((coeff_cont h s k).tendsto v).comp ht).congr'
      (Eventually.of_forall fun n => congrFun (coeff_finite h s (hcov n)) k)
  refine tendsto_nhds_unique (((piece_cont h s j).tendsto v).comp ht) ?_
  exact (((block_cont ρ j).tendsto _ |>.comp hu).const_smul (dyadicWeight s j : ℂ)).congr'
    (Eventually.of_forall fun n => (piece_finite h s (hcov n) j).symm)

theorem block_le (j : ℕ) (v : Little h s) :
    ‖block ρ j (coeff h s v)‖ ≤ dyadicWeight (-s) j * ‖v‖ := by
  have hx := piece_le h s j v
  rw [piece_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (weight_pos _ _)] at hx
  rw [weight_neg, le_inv_mul_iff₀ (weight_pos _ _)]
  exact hx

theorem little_norm_le {v : Little h s} {B : ℝ} (hb : 0 ≤ B) :
    ‖v‖ ≤ B ↔ ∀ j, dyadicWeight s j * ‖block ρ j (coeff h s v)‖ ≤ B := by
  constructor
  · intro hv j
    have ht := (piece_le h s j v).trans hv
    rwa [piece_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (weight_pos _ _)] at ht
  · intro hv
    apply (BoundedContinuousFunction.norm_le (f := (v : BlockSpace)) hb).mpr
    rintro ⟨j,x⟩
    apply ((piece h s j v).norm_coe_le_norm x).trans
    rw [piece_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos _ _)]
    exact hv j

theorem coeff_injective : Function.Injective (coeff h s) := by
  intro v w he
  apply Subtype.ext
  apply DFunLike.coe_injective
  funext p
  obtain ⟨j,x⟩ := p
  change piece h s j v x = piece h s j w x
  rw [piece_eq, piece_eq, he]

theorem coeff_embedding : MeasurableEmbedding (coeff h s) :=
  coordinate_embedding (fun k => (coeff_cont h s k).measurable) (coeff_injective h s)

theorem coeff_sigma :
    MeasurableSpace.comap (coeff h s) inferInstance = borel (Little h s) :=
  (coeff_embedding h s).comap_eq

theorem coeff_image : MeasurableSet (Set.range (coeff h s)) :=
  (coeff_embedding h s).measurableSet_range

theorem coeff_law {μ ν : Measure (Little h s)} [IsFiniteMeasure μ]
    (heq : ∀ S : Finset Frequency,
      μ.map (fun x => S.restrict (coeff h s x)) = ν.map (fun x => S.restrict (coeff h s x))) :
    μ = ν :=
  coordinate_law (fun k => (coeff_cont h s k).measurable) (coeff_injective h s) heq

end Kawasaki
