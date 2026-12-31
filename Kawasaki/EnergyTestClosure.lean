import Kawasaki.EnergyModulus

/-! Extension of a common modulus from continuous to Borel tests. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction
variable {μ η : Measure Phase} [IsFiniteMeasure μ] [IsFiniteMeasure η] {f : Phase → ℝ}

private theorem cap_one (r : ℝ) : ‖min (max r (-1)) 1‖ ≤ 1 := by
  rw [norm_eq_abs,abs_le]
  exact ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩

private theorem cap_gap (u v : ℝ) (h : ‖u‖ ≤ 1) :
    ‖u - min (max v (-1)) 1‖ ≤ ‖u-v‖ := by
  rw [norm_eq_abs,abs_le] at h
  rw [norm_eq_abs,norm_eq_abs,abs_le]
  rcases le_total v (-1) with hv|hv
  · rw [max_eq_right hv,min_eq_left (by norm_num)]
    constructor <;> linarith [abs_nonneg (u-v),le_abs_self (u-v)]
  rw [max_eq_left hv]
  rcases le_total v 1 with hl|hl
  · rw [min_eq_left hl]
    exact abs_le.mp le_rfl
  rw [min_eq_right hl]
  constructor <;> linarith [abs_nonneg (u-v),neg_le_abs (u-v)]

theorem test_closure {b : ℝ} (h : ∀ g : Phase →ᵇ ℝ, (∀ z, ‖g z‖ ≤ 1) →
      |(∫ z, g z ∂μ) - ∫ z, g z ∂η| ≤ b)
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    |(∫ z, f z ∂μ) - ∫ z, f z ∂η| ≤ b := by
  have hi (ξ : Measure Phase) [IsFiniteMeasure ξ] : Integrable f ξ :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,hg,_⟩ := (hi (μ+η)).exists_boundedContinuous_integral_sub_le hε
  rw [integral_add_measure (f := fun z => ‖f z - g z‖) ((hi μ).sub (g.integrable μ)).norm
    ((hi η).sub (g.integrable η)).norm] at hg
  let u : Phase →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => min (max (g z) (-1)) 1)
    ((g.continuous.max continuous_const).min continuous_const) 1 (fun _ => cap_one _)
  have hu := h u (fun _ => cap_one _)
  have ha (ξ : Measure Phase) [IsFiniteMeasure ξ] :
      |(∫ z, f z ∂ξ) - ∫ z, u z ∂ξ| ≤ ∫ z, ‖f z - g z‖ ∂ξ := by
    rw [← integral_sub (hi ξ) (u.integrable ξ),← norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    exact integral_mono ((hi ξ).sub (u.integrable ξ)).norm ((hi ξ).sub (g.integrable ξ)).norm
      (fun z => cap_gap _ _ (hb z))
  have hx := ha μ
  have hy := ha η
  rw [abs_le] at hu hx hy ⊢
  constructor <;> linarith

end Kawasaki.Energy

