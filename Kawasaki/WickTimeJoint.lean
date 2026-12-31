import Kawasaki.WickTimeIdentification

/-! Joint convergence in the product path space with its actual supremum norm. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}

open Finset
variable {ι E : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
  [SecondCountableTopology E] {Y : ι → Ω → E} {X : ι → ℕ → Ω → E}

omit [IsProbabilityMeasure P] [Nonempty ι] in
theorem joint_lp (hm : ∀ i, StronglyMeasurable (Y i)) (hy : ∀ i, AllLp P (Y i)) :
    AllLp P (fun w i => Y i w) := by
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  have hh : Measurable (fun w i => Y i w) := measurable_pi_lambda _ fun i => (hm i).measurable
  refine (AllLp.finset (u := fun i w => ‖Y i w‖) univ (fun i _ => all_norm (hy i))).mono
    hh.aestronglyMeasurable (C := 1) ?_
  intro w
  rw [one_mul,Real.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
  exact (pi_norm_le_iff_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))).mpr
    fun i => single_le_sum (f := fun j => ‖Y j w‖) (fun _ _ => norm_nonneg _) (mem_univ i)

theorem joint_limit (hx : ∀ i j, StronglyMeasurable (X i j)) (hy : ∀ i, StronglyMeasurable (Y i))
    (hf : ∀ i j, AllLp P (X i j)) (hg : ∀ i, AllLp P (Y i))
    (he : ∀ i, MomentLimit P (X i) (Y i)) :
    MomentLimit P (fun j w i => X i j w) (fun w i => Y i w) := by
  intro q hq
  have hq' : 0 ≤ q := by linarith
  have hh := tendsto_finset_sum univ fun i _ => he i q hq
  rw [sum_const_zero] at hh
  refine squeeze_zero (fun _ => integral_nonneg fun _ => by positivity) (fun j => ?_) hh
  have hi i (_ : i ∈ Finset.univ) := ((hf i j).sub (hg i)).norm_rpow hq'
  rw [← integral_finset_sum _ hi]
  refine integral_mono (((joint_lp (Y := fun i => X i j) (fun i => hx i j)
    (fun i => hf i j)).sub (joint_lp hy hg)).norm_rpow hq') (integrable_finset_sum _ hi) ?_
  intro w
  obtain ⟨i,hi,hm⟩ := univ.exists_max_image (fun i => ‖X i j w - Y i w‖) univ_nonempty
  refine le_trans ?_ (single_le_sum (f := fun k => ‖X k j w - Y k w‖^q)
    (fun _ _ => by positivity) hi)
  exact rpow_le_rpow (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun k => hm k (mem_univ k)) hq'

end Kawasaki.Wick

