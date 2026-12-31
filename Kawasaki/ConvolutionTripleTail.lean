import Kawasaki.ConvolutionHeatTriple

/-! Uniform tails in the supremum norm over time of the three sharp Wick powers. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace
open Energy Comparison
variable {Y : Ω → Fin 3 → C(Window T,Little H roughOrder)}
  {χ A σ : ℝ} {Q : Measure (Noise T)}
variable {φ ψ : ℕ → ℕ}
variable {L C r₀ : ℝ} {p q : Phase} {n : ℕ} {f : Phase → ℝ}

def tripleTail (P : Measure Ω) (H : Cutoff ρ) (D : ℝ) (Z : Ω → C(Window T,Spectrum)) (r : ℝ) :=
  ⨆ n : ℕ, P.real {w | r < ‖triple Z H (1/8) D true n w‖}

theorem le_tripleTail (P : Measure Ω) [IsProbabilityMeasure P] (H : Cutoff ρ) (D : ℝ)
    (Z : Ω → C(Window T,Spectrum)) (r : ℝ) (n : ℕ) :
    P.real {w | r < ‖triple Z H (1/8) D true n w‖} ≤ tripleTail P H D Z r :=
  le_ciSup (show BddAbove (Set.range fun n : ℕ =>
    P.real {w | r < ‖triple Z H (1/8) D true n w‖}) from ⟨1,by
      rintro _ ⟨j,rfl⟩
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩) n

theorem Limits.uniform_moment (hy : Limits P H (1/8) 0 D Z Y) :
    ∃ C : ℝ, ∀ n, (∫ w, ‖triple Z H (1/8) D true n w‖ ∂P) ≤ C := by
  let X := triple Z H (1/8) D true
  have he : Tendsto (fun n => ∫ w, ‖X n w - Y w‖ ∂P) atTop (𝓝 0) := by
    simpa [X] using hy.convergence true 1 le_rfl
  obtain ⟨K,hK⟩ := he.bddAbove_range
  have hi := (hy.lp 1 (by simp)).integrable le_rfl
  refine ⟨K + ∫ w, ‖Y w‖ ∂P,fun n => ?_⟩
  have hj := (hy.approximants true n 1 (by simp)).integrable le_rfl
  have hd : Integrable (fun w => ‖X n w - Y w‖) P := (hj.sub hi).norm
  calc
    _ ≤ ∫ w, ‖X n w - Y w‖ + ‖Y w‖ ∂P :=
      integral_mono hj.norm (hd.add hi.norm) fun w => norm_le_norm_sub_add _ _
    _ ≤ _ := by
      rw [integral_add hd hi.norm]
      exact add_le_add (hK ⟨n,rfl⟩) le_rfl

theorem Limits.uniform_tail (hy : Limits P H (1/8) 0 D Z Y) :
    Tendsto (tripleTail P H D Z) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hy.uniform_moment
  have hh : Tendsto (fun r : ℝ => C/r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => measureReal_nonneg.trans (le_tripleTail _ _ _ _ _ 0)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  apply ciSup_le
  intro n
  rw [le_div_iff₀ hr,mul_comm]
  have hi := (hy.approximants true n 1 (by simp)).integrable le_rfl
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) hi.norm r).trans (hC n))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    exact hw.le)) hr.le

end Kawasaki.Convolution

