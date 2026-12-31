import Kawasaki.TimeGridBalance

/-! Increment estimates are stable under differences. Their large even moments give all finite moments of the uniform norm. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p r L : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F G : Ω → C(Window T,E)}
    {hT : 0 < T} {A B : ℝ}

def Increments (P : Measure Ω) (F : Ω → C(Window T,E)) (p : ℕ) (B : ℝ) :=
  ∀ s t : Window T, s.val ≤ t.val →
    (∫ w, ‖F w t - F w s‖^(2*p) ∂P) ≤ B*(t.val-s.val)^p

theorem norm_int {Y : Ω → E} (hy : AllLp P Y) (p : ℕ) : Integrable (fun w => ‖Y w‖^p) P := by
  simpa only [rpow_natCast] using hy.norm_rpow (Nat.cast_nonneg (α := ℝ) p)

theorem sub_bound {X Y : Ω → E} (hx : AllLp P X) (hy : AllLp P Y) (p : ℕ) :
    (∫ w, ‖X w - Y w‖^p ∂P) ≤ 2^p*((∫ w, ‖X w‖^p ∂P)+(∫ w, ‖Y w‖^p ∂P)) := by
  rw [← integral_add (norm_int hx _) (norm_int hy _),← integral_const_mul]
  refine integral_mono (norm_int (hx.sub hy) _)
    (((norm_int hx _).add (norm_int hy _)).const_mul _) fun w => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _).trans
    (Refresh.sum_power (norm_nonneg _) (norm_nonneg _) _)

theorem Increments.sub (hf : Increments P F p B) (hg : Increments P G p B)
    (hf' : ∀ t, AllLp P (fun w => F w t)) (hg' : ∀ t, AllLp P (fun w => G w t)) :
    Increments P (F-G) p (2^(2*p)*(B+B)) := by
  intro s t hst
  simp only [Pi.sub_apply,ContinuousMap.sub_apply,sub_sub_sub_comm (F _ t) (G _ t)]
  refine (sub_bound ((hf' t).sub (hf' s)) ((hg' t).sub (hg' s)) _).trans ?_
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hf s t hst) (hg s t hst)) (by positivity)

theorem path_all (hT : 0 < T) (hm : AEStronglyMeasurable F P)
    (hs : ∀ t, AllLp P (fun w => F w t))
    (hA : ∀ p : ℕ, ∃ A ≥ (0:ℝ), ∀ t, (∫ w, ‖F w t‖^(2*p) ∂P) ≤ A)
    (hB : ∀ p : ℕ, 3 ≤ p → ∃ B ≥ (0:ℝ), Increments P F p B) : AllLp P F := by
  intro q hq
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hq
  let p := n+3
  have hp : 3 ≤ p := by unfold p; omega
  have hh : (n:ℝ≥0∞) ≤ (↑(2*p:ℕ) : ℝ≥0∞) := by exact_mod_cast (by unfold p; omega : n ≤ 2*p)
  have hh' := hn.trans_le hh
  obtain ⟨A,ha,hu⟩ := hA p
  obtain ⟨B,hb,hv⟩ := hB p hp
  have hi := (sup_moment hT zero_lt_one hp ha hb hm
    (fun t => ⟨norm_int (hs t) _,hu t⟩)
    (fun s t h => ⟨norm_int ((hs t).sub (hs s)) _,hv s t h⟩)).1
  apply MemLp.mono_exponent _ hh'.le
  rw [← integrable_norm_rpow_iff hm ((zero_le q).trans_lt hh').ne' (by finiteness),
    ENNReal.toReal_natCast]
  simpa only [rpow_natCast]

end Kawasaki.TimeGrid

