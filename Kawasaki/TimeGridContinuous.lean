import Kawasaki.TimeGridLeft

/-! Continuity of the uniform grid limit from adjacent and interlevel estimates. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Window T → Ω → E}
  {hT : 0 < T} {A B : ℝ}

def version (hT : 0 < T) (X : Window T → Ω → E) (w : Ω) (t : Window T) :=
  limUnder atTop (fun j => X (left hT j t) w)

variable [CompleteSpace E]

omit [MeasurableSpace Ω] in
theorem continuous_version (hT : 0 < T) {w : Ω}
    (hs : ∀ j t, dist (X (left hT j t) w) (X (left hT (j+1) t) w) ≤ A*((2:ℝ)⁻¹)^j)
    (hn : ∀ (j : ℕ) (t v : Window T), dist t v < T/count 1 j →
      dist (X (left hT j t) w) (X (left hT j v) w) ≤ B*((2:ℝ)⁻¹)^j) :
    Continuous (version hT X w) := by
  have he (t : Window T) (j : ℕ) :
      dist (X (left hT j t) w) (version hT X w t) ≤ A*((2:ℝ)⁻¹)^j / (1-2⁻¹) := by
    have hc := cauchySeq_of_le_geometric (2:ℝ)⁻¹ A (f := fun n => X (left hT n t) w)
      (by norm_num) (fun n => hs n t)
    exact dist_le_of_le_geometric_of_tendsto _ A (by norm_num)
      (fun n => hs n t) hc.tendsto_limUnder j
  rw [Metric.continuous_iff]
  intro v ε hε
  have hz : Tendsto (fun j : ℕ => (4*A+B)*((2:ℝ)⁻¹)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
      (by norm_num)).const_mul (4*A+B)
  obtain ⟨j,hj⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  have hp := count_pos Nat.one_pos j
  refine ⟨T/count 1 j,by positivity,fun t ht => ?_⟩
  refine (dist_triangle4 _ (X (left hT j t) w) (X (left hT j v) w) _).trans_lt ?_
  rw [dist_comm _ (X (left hT j t) w)]
  refine (add_le_add (add_le_add (he t j) (hn j t v ht)) (he v j)).trans_lt ?_
  convert hj using 1
  ring

theorem Control.continuous (h : Control P X p B) (hT : 0 < T) :
    ∀ᵐ w ∂P, Continuous (version hT X w) := by
  have h₁ := h.pairs hT (fun j => count 1 (j+1)+1) (fun _ => le_rfl)
    (fun j i => atIndex hT (count 1 j) (i/16)) (fun j i => atIndex hT (count 1 (j+1)) i)
    (by
      intro j i hi
      simp only [succ] at hi ⊢
      exact step hT (count_pos Nat.one_pos _) (by omega))
  have h₂ := h.pairs hT (count 1) (fun j => by rw [succ]; omega)
    (fun j i => atIndex hT (count 1 j) i) (fun j i => atIndex hT (count 1 j) (i+1))
    (fun _ _ hi => adjacent hT hi)
  filter_upwards [h₁,h₂] with w hw hw'
  obtain ⟨A,_,ha⟩ := hw
  obtain ⟨C,hC,hc⟩ := hw'
  refine continuous_version (A := A) (B := C) hT ?_ ?_
  · intro j t
    simpa only [index_succ,left] using ha j _ (Nat.lt_succ_of_le (index_le hT (count 1 (j+1)) t))
  · intro j t v htv
    exact neighbor hT (count_pos Nat.one_pos _) (fun u => X u w) (by positivity) (hc j) htv

end Kawasaki.TimeGrid

