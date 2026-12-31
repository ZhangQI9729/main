import Kawasaki.HeatIncrements

/-! Deterministic covers and outer probability bounds. In particular,
events with uncountable time quantifiers need no measurability shortcut. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki
variable {Ω E : Type} [PseudoMetricSpace E] {T h r t s : ℝ}

def slots (T h : ℝ) := range (⌊T/h⌋₊+1)

theorem slots_card (hT : 0 ≤ T) (hh : 0 < h) (hh' : h ≤ 1) :
    ((slots T h).card : ℝ) ≤ (T+1)/h := by
  rw [slots,card_range,Nat.cast_add,Nat.cast_one,add_div]
  exact add_le_add (Nat.floor_le (div_nonneg hT hh.le)) ((one_le_div hh).mpr hh')

theorem slot_mem (hh : 0 < h) (ht : t ∈ Set.Icc 0 T) :
    ⌊t/h⌋₊ ∈ slots T h ∧ t ∈ Set.Icc (⌊t/h⌋₊*h) (⌊t/h⌋₊*h+h) := by
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right ht.2 hh.le))), (le_div_iff₀ hh).mp
      (Nat.floor_le (div_nonneg ht.1 hh.le)), ?_⟩
  simpa only [add_mul,one_mul] using ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t/h))).le

theorem slot_pair (hh : 0 < h) (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T)
    (hd : |t-s| ≤ h) :
    ∃ j ∈ slots T h, t ∈ Set.Icc (j*h) (j*h+2*h) ∧ s ∈ Set.Icc (j*h) (j*h+2*h) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  rcases le_total t s with he|he
  · obtain ⟨hm,h1,h2⟩ := slot_mem hh ht
    exact ⟨_,hm,⟨h1,by linarith⟩,h1.trans he,by linarith⟩
  obtain ⟨hm,h1,h2⟩ := slot_mem hh hs
  exact ⟨_,hm,⟨h1.trans he,by linarith⟩,h1,by linarith⟩

def oscEvent (Y : ℝ → Ω → E) (T h r : ℝ) : Set Ω :=
  {w | ∃ t ∈ Set.Icc 0 T, ∃ s ∈ Set.Icc 0 T, |t-s| ≤ h ∧ r < dist (Y t w) (Y s w)}

def Modulus {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, ℝ → Ω n → E) (T : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ η : ℝ, 0 < η → ∃ h : ℝ, 0 < h ∧
    ∀ᶠ n in atTop, (μ n).real (oscEvent (Y n) T h r) ≤ η

theorem oscEvent_mono {g : ℝ} (hg : g ≤ h) (Y : ℝ → Ω → E) (T r : ℝ) :
    oscEvent Y T g r ⊆ oscEvent Y T h r := by
  rintro w ⟨t,ht,s,hs,he,hr⟩
  exact ⟨t,ht,s,hs,he.trans hg,hr⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem finite_union_bound {I : Type} (u : Finset I) (A : I → Set Ω) {B : Set Ω} {c : ℝ}
    (he : ∀ w ∈ B, ∃ i ∈ u, w ∈ A i) (hp : ∀ i ∈ u, μ.real (A i) ≤ c) :
    μ.real B ≤ u.card * c := by
  refine le_trans (measureReal_mono (s₂ := ⋃ i ∈ u, A i) (fun w hw =>
    Set.mem_iUnion₂.mpr (by obtain ⟨i,hi,ha⟩ := he w hw; exact ⟨i,hi,ha⟩)) (measure_ne_top _ _)) ?_
  exact (measureReal_biUnion_finset_le u A).trans
    ((sum_le_sum hp).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem markov_power {Z : Ω → ℝ} {p C : ℝ} (hr : 0 < r) (hp : 0 ≤ p)
    (hz : ∀ w, 0 ≤ Z w) (hi : Integrable (fun w => Z w ^ p) μ)
    (he : (∫ w, Z w ^ p ∂μ) ≤ C) :
    μ.real {w | r ≤ Z w} ≤ C/r^p := by
  refine le_trans (measureReal_mono (s₂ := {w | r^p ≤ Z w ^ p})
    (fun w hw => Real.rpow_le_rpow hr.le hw hp)) ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w =>
    Real.rpow_nonneg (hz w) _) hi _).trans he

end Kawasaki
