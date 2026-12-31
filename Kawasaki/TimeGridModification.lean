import Kawasaki.TimeGridContinuous

/-! A strongly measurable continuous modification preserving every deterministic-time random variable. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Window T → Ω → E}
  {hT : 0 < T} {A B : ℝ}

theorem Control.fixed (h : Control P X p B) (hT : 0 < T) (t : Window T) :
    ∀ᵐ w ∂P, version hT X w t = X t w := by
  have h₀ := h.pairs hT (fun _ => 1) (fun _ => Nat.succ_pos _)
    (fun j _ => left hT j t) (fun _ _ => t) (fun j _ _ => left_error hT j t)
  filter_upwards [h₀] with w hw
  obtain ⟨C,_,hc⟩ := hw
  apply Tendsto.limUnder_eq
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => hc j 0 Nat.one_pos) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (by norm_num)).const_mul C

theorem Control.modification [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (h : Control P X p B) (hT : 0 < T)
    (hm : ∀ t, Measurable (X t)) :
    ∃ Y : Ω → C(Window T,E), StronglyMeasurable Y ∧
      ∀ t, ∀ᵐ w ∂P, Y w t = X t w := by
  classical
  letI : MeasurableSpace C(Window T,E) := borel _
  letI : BorelSpace C(Window T,E) := ⟨rfl⟩
  obtain ⟨A,hA,hAm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp (h.continuous hT))
  let Y (w : Ω) : C(Window T,E) := if hw : w ∈ A then 0 else
    ⟨version hT X w,of_not_not fun he => hw (hA he)⟩
  refine ⟨Y,Measurable.stronglyMeasurable ?_,fun t => ?_⟩
  · obtain ⟨u,hu⟩ := window_embedding (E := E) hT.le
    apply hu.measurable_comp_iff.mp
    apply measurable_pi_lambda
    intro i
    have hv : Measurable (fun w => version hT X w (u i)) :=
      (StronglyMeasurable.limUnder (l := atTop)
        (f := fun j => X (left hT j (u i))) (fun _ => (hm _).stronglyMeasurable)).measurable
    have he : (fun w => Y w (u i)) = fun w => if w ∈ A then 0 else version hT X w (u i) := by
      funext w
      by_cases hw : w ∈ A <;> simp [Y,hw]
    change Measurable (fun w => Y w (u i))
    rw [he]
    exact Measurable.ite hAm measurable_const hv
  · filter_upwards [h.fixed hT t,show ∀ᵐ w ∂P, w ∉ A by simpa [ae_iff]] with w he hw
    simpa [Y,hw] using he

end Kawasaki.TimeGrid

