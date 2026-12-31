import Kawasaki.ModeToProjection

/-! Uniform moments of the lower Wick powers under any process with the prescribed one-time law. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}
variable {E V : Type} [NormedAddCommGroup E] [NormedAddCommGroup V]
  {F : Ω → E} {G : Ω → V} {q j J n : ℕ} {A B C t : ℝ}

theorem uniform_cutoffs {G : Bool → ℕ → Ω → E} (h : JointCauchy P G)
    (hi : ∀ b i, AllLp P (G b i)) (hq : 0 < q) :
    ∃ B ≥ (0:ℝ), ∀ b i, (∫ x, ‖G b i x‖^q ∂P) ≤ B := by
  obtain ⟨N,hN⟩ := h q (by exact_mod_cast hq) 1 zero_lt_one
  let cost (b i) := ∫ x, ‖G b i x‖^q ∂P
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun a : Bool × Fin (N+1) => cost a.1 a.2)
  have hh : 0 ≤ cost false N := integral_nonneg fun _ => by positivity
  refine ⟨max C (2^q*(1+cost false N)), (le_max_of_le_right (by positivity)),fun b i => ?_⟩
  rcases le_total i N with hil|hil
  · exact le_max_of_le_left (hC (Set.mem_range_self (f := fun a : Bool × Fin (N+1) => cost a.1 a.2) (b,⟨i,Nat.lt_succ_of_le hil⟩)))
  apply le_max_of_le_right
  have hd := hN i hil N le_rfl b false
  simp only [rpow_natCast] at hd
  let D x := ‖G b i x-G false N x‖^q
  let U x := ‖G false N x‖^q
  have hD : Integrable D P := TimeGrid.norm_int ((hi _ _).sub (hi _ _)) _
  have hU : Integrable U P := TimeGrid.norm_int (hi _ _) _
  apply le_trans (b := ∫ x, 2^q*(D x + U x) ∂P)
  · apply integral_mono (TimeGrid.norm_int (hi _ _) _) ((hD.add hU).const_mul _)
    intro x
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add _ (G false N x)) _).trans
      (Refresh.sum_power (norm_nonneg _) (norm_nonneg _) _)
  rw [integral_const_mul,integral_add hD hU]
  exact mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) (by positivity)

omit [IsProbabilityMeasure P] in
theorem Marginals.uniform (hz : Marginals P Z M D) (H : Cutoff ρ)
    (hD : 0 < D) (hs : 0 < s) (hm : m ≤ 4) (hq : 0 < q)
    (e : Bool) {y : ℕ → ℝ} (hy : Chaos.unitRadii y) :
    ∃ B ≥ (0:ℝ), ∀ b J t, (∫ w, ‖Chaos.radiusPair H (-s) D m e y b J (Z w t)‖^q ∂P) ≤ B := by
  obtain ⟨B,hB,hu⟩ := uniform_cutoffs (Chaos.radius_cauchy H M hD e hy hs hm)
    (Chaos.radiusPair_lp H _ M D m e y) hq
  refine ⟨B,hB,fun b J t => ?_⟩
  have hh := hu b J
  rw [← (hz t).map_eq,integral_map (hz t).measurable.aemeasurable
    (((Chaos.radiusPair_cont _ _ _ _ _ _ _ _).norm.pow q).aestronglyMeasurable)] at hh
  exact hh

end Kawasaki.Wick

