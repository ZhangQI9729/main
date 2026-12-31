import Kawasaki.RunningMax

/-! A direct proof of Doob's Lᵖ inequality at arbitrary finite
observation times. The constant 4^p is uniform in the finite set. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝓕 : Filtration ℝ m} {M : ℝ → Ω → ℝ} {s t K p : ℝ} {D : Finset ℝ}
  (h : Martingale M 𝓕 μ)
include h

theorem level_integrable (D : Finset ℝ) (hK : 0 ≤ K) (hp : 0 ≤ p) :
    Integrable (levelPow M D K p) μ := by
  exact Integrable.of_bound
    (levelPow_measurable (fun r _ => ((h.stronglyMeasurable r).mono (𝓕.le r)).measurable)
      _ _).aestronglyMeasurable (K^p)
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (levelPow_bounds M D hK hp w).1]
      exact (levelPow_bounds M D hK hp w).2)

theorem level_abs_integrable (D : Finset ℝ) (hK : 0 ≤ K) (hp : 0 ≤ p) (t : ℝ) :
    Integrable (fun w => levelPow M D K p w * |M t w|) μ :=
  (h.integrable t).abs.bdd_mul (level_integrable h D hK hp).aestronglyMeasurable
    (c := K^p) (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (levelPow_bounds M D hK hp w).1]
      exact (levelPow_bounds M D hK hp w).2)

theorem doob_weighted (hK : 0 ≤ K) (hp : 2 ≤ p) (hD : ∀ r ∈ D, r ≤ t) :
    (∫ w, levelPow M D K p w ∂μ) ≤ 2*∫ w, levelPow M D K (p-1) w * |M t w| ∂μ := by
  have hp' : 0 < p-1 := by linarith
  have hp₀ : 0 < p := by linarith
  induction D using Finset.induction_on_max with
  | h0 =>
    simp [levelPow,capped,min_eq_right hK,Real.zero_rpow hp'.ne',Real.zero_rpow hp₀.ne']
  | step s D hs ih =>
    have hst := hD s (mem_insert_self _ _)
    have ih' := ih (fun r hr => (hs r hr).le.trans hst)
    let E := insert s D
    let U w := levelPow M E K (p-1) w - levelPow M D K (p-1) w
    have hm (A : Finset ℝ) (ha : ∀ r ∈ A, r ≤ s) :
        Measurable[𝓕 s] (levelPow M A K (p-1)) :=
      levelPow_measurable (fun r hr => (h.stronglyAdapted.stronglyMeasurable_le
        (ha r hr)).measurable) _ _
    have hu : Measurable[𝓕 s] U :=
      (hm E (fun r hr => (mem_insert.mp hr).elim Eq.le fun e => (hs r e).le)).sub
        (hm D fun r hr => (hs r hr).le)
    have hb (w : Ω) : 0 ≤ U w ∧ U w ≤ K^(p-1) :=
      ⟨sub_nonneg.mpr (levelPow_mono M (subset_insert _ _) hK hp'.le w),
        (sub_le_self _ (levelPow_bounds M D hK hp'.le w).1).trans (levelPow_bounds M E hK hp'.le w).2⟩
    have hx (w : Ω) :
        levelPow M E K p w - levelPow M D K p w ≤ 2*(U w * |M s w|) := by
      apply power_max_step (le_min hK (maxMesh_nonneg _ _ _))
        (min_le_min le_rfl (maxMesh_mono (subset_insert _ _) w)) _ hp
      rw [maxMesh_insert,max_comm (|M s w|),min_max_distrib_left]
      exact max_le_max le_rfl (min_le_right _ _)
    have hi (u : ℝ) : Integrable (fun w => U w * |M u w|) μ :=
      (h.integrable u).abs.bdd_mul (hu.mono (𝓕.le s) le_rfl).aestronglyMeasurable
        (c := K^(p-1)) (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs,abs_of_nonneg (hb w).1]; exact (hb w).2)
    have hle := integral_mono ((level_integrable h E hK hp₀.le).sub
      (level_integrable h D hK hp₀.le)) ((hi s).const_mul 2) hx
    rw [integral_sub' (level_integrable h E hK hp₀.le) (level_integrable h D hK hp₀.le),
      integral_const_mul] at hle
    have hu' := weighted_abs h hst hu hb
    have eq : (∫ w, U w* |M t w| ∂μ) = (∫ w, levelPow M E K (p-1) w* |M t w| ∂μ) -
        ∫ w, levelPow M D K (p-1) w* |M t w| ∂μ := by
      rw [← integral_sub (level_abs_integrable h E hK hp'.le t)
        (level_abs_integrable h D hK hp'.le t)]
      simp only [U,sub_mul]
    rw [eq] at hu'
    change (∫ w, levelPow M E K p w ∂μ) ≤ _
    linarith

theorem doob_mesh (hK : 0 ≤ K) (hp : 2 ≤ p) (hD : ∀ r ∈ D, r ≤ t)
    (hi : Integrable (fun w => |M t w| ^ p) μ) :
    (∫ w, levelPow M D K p w ∂μ) ≤ 4^p * ∫ w, |M t w| ^ p ∂μ := by
  have h1 := doob_weighted h hK hp hD
  have h2 := level_abs_integrable h D hK (show 0 ≤ p-1 by linarith) t
  have h3 := level_integrable h D hK (show 0 ≤ p by linarith)
  have he := integral_mono (h2.const_mul 4) (h3.add (hi.const_mul (4^p)))
    (fun w => power_absorb (show 0 ≤ capped M D K w from le_min hK (maxMesh_nonneg _ _ _))
      (abs_nonneg (M t w)) hp)
  rw [integral_const_mul,integral_add' h3 (hi.const_mul _),integral_const_mul] at he
  linarith

end Kawasaki
