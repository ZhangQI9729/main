import Kawasaki.LeftState

/-! Exact pathwise sums over the finitely many state changes
in a half-open time interval. -/
open Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem.StepPath
variable {S : Type} {w : ℝ → S} {a b c t : ℝ} (h : StepPath w)

def jumps (a b : ℝ) : Finset ℝ :=
  ((h.finite_jumps a b).subset (show {t ∈ Set.Ioc a b | h.pre t ≠ w t} ⊆ _ from
    fun _ ht => ⟨Set.Icc_subset_uIcc ⟨ht.1.1.le,ht.1.2⟩,ht.2⟩)).toFinset

@[simp] theorem mem_jumps : t ∈ h.jumps a b ↔ (a < t ∧ t ≤ b) ∧ h.pre t ≠ w t :=
  Set.Finite.mem_toFinset _

@[simp] theorem jumps_same (a : ℝ) : h.jumps a a = ∅ := by
  ext t
  simp only [mem_jumps,notMem_empty,iff_false]
  exact fun ht => ht.1.1.not_ge ht.1.2

theorem jumps_add (hab : a ≤ b) (hbc : b ≤ c) :
    h.jumps a c = h.jumps a b ∪ h.jumps b c := by
  ext t
  simp only [mem_jumps,mem_union]
  grind

theorem jumps_subset {s t : ℝ} (ha : a ≤ s) (hb : t ≤ b) : h.jumps s t ⊆ h.jumps a b := by
  intro x hx
  rw [mem_jumps] at *
  exact ⟨⟨ha.trans_lt hx.1.1,hx.1.2.trans hb⟩,hx.2⟩

def jumpSum (a b : ℝ) (F : ℝ → ℝ) := ∑ t ∈ h.jumps a b, F t

@[simp] theorem jumpSum_same (a : ℝ) (F : ℝ → ℝ) : h.jumpSum a a F = 0 := by simp [jumpSum]

theorem jumpSum_add (hab : a ≤ b) (hbc : b ≤ c) (F : ℝ → ℝ) :
    h.jumpSum a c F = h.jumpSum a b F + h.jumpSum b c F := by
  rw [jumpSum,h.jumps_add hab hbc,sum_union]
  · rfl
  rw [disjoint_left]
  exact fun _ hu hv => (h.mem_jumps.mp hv).1.1.not_ge (h.mem_jumps.mp hu).1.2

theorem constant (hab : a ≤ b) (he : h.jumps a b = ∅) : w b = w a := by
  letI : TopologicalSpace S := ⊥
  letI : DiscreteTopology S := ⟨rfl⟩
  have hc : ContinuousOn w (Set.Icc a b) := by
    intro t ht
    refine (continuousWithinAt_const (b := w t)).congr_of_eventuallyEq ?_ rfl
    obtain ⟨u,hu,hf⟩ := h.1 t
    obtain ⟨v,hv,hg⟩ := h.pre_spec t
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hv hu)] with r hr hr'
    rcases lt_or_ge r t with hrt|hrt
    · have hp : h.pre t = w t := by
        by_contra hne
        have hm : t ∈ h.jumps a b := h.mem_jumps.mpr ⟨⟨hr.1.trans_lt hrt,ht.2⟩,hne⟩
        simp [he] at hm
      exact (hg r hr'.1 hrt).trans hp
    exact hf r hrt hr'.2
  exact isPreconnected_Icc.constant hc (Set.right_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hab)

theorem pre_of_singleton (he : h.jumps a b = {t}) : h.pre t = w a ∧ w b = w t := by
  have ht := (h.mem_jumps.mp (show t ∈ h.jumps a b by rw [he]; simp)).1
  constructor
  · apply h.pre_eq ht.1
    intro r har hrt
    apply h.constant har.le
    exact eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hm := h.jumps_subset (le_refl a) (hrt.le.trans ht.2) hx
      rw [he,mem_singleton] at hm
      exact hrt.not_ge (hm ▸ (h.mem_jumps.mp hx).1.2)
  · apply h.constant ht.2
    exact eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hm := h.jumps_subset ht.1.le (le_refl b) hx
      rw [he,mem_singleton] at hm
      exact (h.mem_jumps.mp hx).1.1.ne hm.symm

theorem one_jump (hab : a ≤ b) (he : ∀ x ∈ h.jumps a b, ∀ y ∈ h.jumps a b, x = y)
    (G : S → S → ℝ) (hg : ∀ x, G x x = 0) :
    h.jumpSum a b (fun t => G (h.pre t) (w t)) = G (w a) (w b) := by
  rcases (h.jumps a b).eq_empty_or_nonempty with hz|⟨t,ht⟩
  · simp [jumpSum,hz,h.constant hab hz,hg]
  have hs : h.jumps a b = {t} :=
    eq_singleton_iff_unique_mem.mpr ⟨ht,fun x hx => he x hx _ ht⟩
  have hu := h.pre_of_singleton hs
  simp [jumpSum,hs,hu.1,hu.2]

end Kawasaki.JumpSystem.StepPath

