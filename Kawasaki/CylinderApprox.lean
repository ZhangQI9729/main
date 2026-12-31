import Kawasaki.ProductChange
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! A one-sided bound on all finite-dimensional projections is a
bound on every measurable set in the product sigma algebra. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r : J → ℝ} {X : Ω → J → ℝ} {g : J → Ω → ℝ} {A : Finset J}

open scoped symmDiff

theorem cylinder_bound {μ ν : Measure (J → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : ℝ} (h : ∀ (S : Finset J) (s : Set (S → ℝ)), MeasurableSet s →
      (μ.map S.restrict).real s ≤ (ν.map S.restrict).real s + C)
    {s : Set (J → ℝ)} (hs : MeasurableSet s) : μ.real s ≤ ν.real s + C := by
  let R := measurableCylinders (fun _ : J => ℝ)
  have hR : IsSetRing R := ⟨empty_mem_measurableCylinders _,
    fun _ _ => union_mem_measurableCylinders,fun _ _ => diff_mem_measurableCylinders⟩
  have hU : ∃ D : Set (Set (J → ℝ)), D.Countable ∧ D ⊆ R ∧ (μ+ν) (⋃₀ D)ᶜ = 0 :=
    ⟨{univ},Set.countable_singleton _,singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _),by simp⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨t,ht,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing hR hU
    generateFrom_measurableCylinders.symm hs (ENNReal.ofReal_pos.mpr hε)
  have he' : (μ+ν).real (t ∆ s) < ε := (ENNReal.lt_ofReal_iff_toReal_lt
    (measure_ne_top _ _)).mp he
  rw [measureReal_add_apply] at he'
  have hmt := MeasurableSet.of_mem_measurableCylinders ht
  have h₁ := MeasuredSets.real_sub_real_le_dist (μ := μ) ⟨s,hs⟩ ⟨t,hmt⟩
  have h₂ := MeasuredSets.real_sub_real_le_dist (μ := ν) ⟨t,hmt⟩ ⟨s,hs⟩
  rw [dist_comm] at h₁
  change μ.real s - μ.real t ≤ μ.real (t ∆ s) at h₁
  change ν.real t - ν.real s ≤ ν.real (t ∆ s) at h₂
  have ht' : μ.real t ≤ ν.real t + C := by
    obtain ⟨S,a,ha,rfl⟩ := (mem_measurableCylinders _).mp ht
    have ha' := h S a ha
    have hm : Measurable (S.restrict : (J → ℝ) → (S → ℝ)) := S.measurable_restrict
    rw [measureReal_def,measureReal_def,Measure.map_apply hm ha,Measure.map_apply hm ha] at ha'
    exact ha'
  linarith

theorem rotate_projection (hx : Measurable X) (u r : J → ℝ) (S : Finset J) :
    ((P.prod (product u)).map (rotate X r 1)).map S.restrict =
      (P.prod (normalProduct (fun i : S => u i))).map
        (rotate (S.restrict ∘ X) (fun i : S => r i) 1) := by
  rw [Measure.map_map S.measurable_restrict (rotate_meas hx _ _)]
  have he : normalProduct (fun i : S => u i) = (product u).map S.restrict :=
    (Measure.infinitePi_map_restrict (μ := fun i => law (u i))).symm
  have hm := Measure.map_prod_map P (product u) measurable_id S.measurable_restrict
  rw [Measure.map_id] at hm
  rw [he,hm,Measure.map_map (rotate_meas (S.measurable_restrict.comp hx) _ _)
    (measurable_id.prodMap S.measurable_restrict)]
  rfl

end Kawasaki.Reversal
