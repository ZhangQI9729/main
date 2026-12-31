import Kawasaki.ContactDrift

/-! Continuous induction for finitely many pairs. Multiplication by
t+1 removes the singularity of the barrier at the left endpoint. -/
open Filter Set Real
open scoped Topology
noncomputable section
namespace Kawasaki.Auxiliary
variable {ι : Type} [Fintype ι] {Y V : ℝ → ι → ℝ} {L D C : ℝ}

theorem fence {f : ℝ → ι → ι → ℝ} (hc : ∀ i j, Continuous fun t => f t i j)
    (ha : ∀ i j, f (-1) i j ≤ C)
    (hd : ∀ t ∈ Ico (-1:ℝ) 0, (∀ i j, f t i j ≤ C) → ∀ i j, f t i j = C →
      ∃ v, v < 0 ∧ HasDerivWithinAt (fun r => f r i j) v (Ici t) t) :
    ∀ i j, f 0 i j ≤ C := by
  let S := {t | ∀ i j, f t i j ≤ C}
  have hS : IsClosed S := by
    simp only [S,setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (hc i j) continuous_const
  change (0:ℝ) ∈ S
  apply (hS.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt ha (by norm_num : (-1:ℝ) ≤ 0)
  rintro t ⟨ht,ht'⟩
  have hr : ∀ᶠ r in 𝓝[>] t, ∀ i j, f r i j ≤ C := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rcases lt_or_eq_of_le (ht i j) with hl|he
    · exact ((hc i j).continuousWithinAt (s := Ioi t) (x := t)).tendsto.eventually
        (ge_mem_nhds hl)
    obtain ⟨v,hv,hv'⟩ := hd t ht' ht i j he
    have hh := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hv'.Ioi_of_Ici
    filter_upwards [hh.eventually (ge_mem_nhds hv),self_mem_nhdsWithin] with r hr hr'
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hr'),zero_mul,he] at hr
    exact sub_nonpos.mp hr
  obtain ⟨r,hr',hr''⟩ := (hr.and (Ioc_mem_nhdsGT ht'.2)).exists
  exact ⟨r,hr',hr''⟩

theorem barrier (hD : 0 < D) (hL : 1 ≤ L) (hc : Continuous Y)
    (hd : ∀ t, HasDerivWithinAt Y (V t) (Ici t) t)
    (h : ∀ t ∈ Icc (-1:ℝ) 0, ∀ b ≥ L, (∀ i j, Y t i-Y t j ≤ b) →
      ∀ i j, Y t i-Y t j = b → V t i-V t j ≤ -(D/256)*b^3) :
    ∀ i j, Y 0 i-Y 0 j ≤ L + 256/D := by
  let f (t : ℝ) (i j : ι) := (t+1)*(Y t i-Y t j-L)
  have he : ∀ i j, f 0 i j ≤ 256/D := by
    apply fence (fun i j => by unfold f; fun_prop) (fun i j => by
      simp [f]; positivity)
    intro t ht hs i j hij
    simp only [f] at hs hij
    have hp : 0 < 256/D := by positivity
    have ht' : 0 < t+1 := by
      rcases ht.1.eq_or_lt with he|he
      · rw [← he] at hij
        norm_num at hij
        linarith
      · linarith
    let b := Y t i-Y t j
    have hs' : 0 < b-L := pos_of_mul_pos_right (hij.trans_gt hp) ht'.le
    have hb : 1 ≤ b := hL.trans (sub_pos.mp hs').le
    have hall (u v : ι) : Y t u-Y t v ≤ b := by
      have hu := le_of_mul_le_mul_left ((hs u v).trans_eq hij.symm) ht'
      unfold b
      linarith
    have hv := h t (Ico_subset_Icc_self ht) b (sub_pos.mp hs').le hall i j rfl
    have hm : 256 ≤ (t+1)*b*D := by
      rw [← div_le_iff₀ hD,← hij]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (zero_le_one.trans hL)) ht'.le
    refine ⟨1*(b-L)+(t+1)*(V t i-V t j),?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_left hv ht'.le,
        mul_le_mul_of_nonneg_right hm (sq_nonneg b),
        le_self_pow₀ hb (by decide : (2:ℕ) ≠ 0)]
    · exact (((hasDerivAt_id' t).add_const 1).hasDerivWithinAt).mul
        (((hasDerivWithinAt_pi.mp (hd t) i).sub
          (hasDerivWithinAt_pi.mp (hd t) j)).sub_const L)
  intro i j
  have hh := he i j
  simp only [f,zero_add,one_mul] at hh
  linarith

end Kawasaki.Auxiliary
