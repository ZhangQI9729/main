import Kawasaki.FiniteChanges

/-! In a finite discrete space a càdlàg path is locally constant
immediately to the left and immediately to the right of every time.
Choose its value from the rational times strictly to its right. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem

def StepPath {S : Type} (w : ℝ → S) : Prop :=
  (∀ t, ∃ u > t, ∀ r, t ≤ r → r < u → w r = w t) ∧
  (∀ t, ∃ v < t, ∃ z, ∀ r, v < r → r < t → w r = z)

def rationalTimes : Set ℝ := Set.range (fun q : ℚ => (q:ℝ))

theorem time_between {s t : ℝ} (h : s < t) :
    ∃ r ∈ rationalTimes, s < r ∧ r < t := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  exact ⟨q,Set.mem_range_self q,hq,hq'⟩

def nearRight (t : ℝ) (n : ℕ) :=
  (time_between (show t < t+(1/2:ℝ)^n from lt_add_of_pos_right _ (by positivity))).choose

theorem nearRight_spec (t : ℝ) (n : ℕ) :
    nearRight t n ∈ rationalTimes ∧ t < nearRight t n ∧ nearRight t n < t+(1/2:ℝ)^n :=
  (time_between (show t < t+(1/2:ℝ)^n from lt_add_of_pos_right _ (by positivity))).choose_spec

theorem nearRight_lt {t u : ℝ} (htu : t < u) : ∀ᶠ n in atTop, nearRight t n < u := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr htu))] with n hn
  exact (nearRight_spec t n).2.2.trans (by linarith)

variable {S : Type} {w : ℝ → S}

def RationalLimits (w : ℝ → S) : Prop :=
  (∀ t, ∃ u > t, ∃ z, ∀ r ∈ rationalTimes, t < r → r < u → w r = z) ∧
  (∀ t, ∃ v < t, ∃ z, ∀ r ∈ rationalTimes, v < r → r < t → w r = z)

def RationalLimits.path (h : RationalLimits w) (t : ℝ) := (h.1 t).choose_spec.2.choose

theorem RationalLimits.right (h : RationalLimits w) (t : ℝ) :
    ∃ u > t, ∀ r ∈ rationalTimes, t < r → r < u → w r = h.path t :=
  ⟨_,(h.1 t).choose_spec.1,(h.1 t).choose_spec.2.choose_spec⟩

theorem RationalLimits.of_interval (h : RationalLimits w) {a b t : ℝ} {z : S}
    (he : ∀ r ∈ rationalTimes, a < r → r < b → w r = z) (ha : a ≤ t) (hb : t < b) :
    h.path t = z := by
  obtain ⟨u,hu,ht⟩ := h.right t
  obtain ⟨r,hr,htr,hru⟩ := time_between (lt_min hb hu)
  exact (ht r hr htr (lt_min_iff.mp hru).2).symm.trans
    (he r hr (ha.trans_lt htr) (lt_min_iff.mp hru).1)

theorem RationalLimits.step (h : RationalLimits w) : StepPath h.path := by
  constructor
  · intro t
    obtain ⟨u,hu,ht⟩ := h.right t
    exact ⟨u,hu,fun _ hr hr' => h.of_interval ht hr hr'⟩
  · intro t
    obtain ⟨v,hv,z,ht⟩ := h.2 t
    exact ⟨v,hv,z,fun _ hr hr' => h.of_interval ht hr.le hr'⟩

theorem RationalLimits.eventually (h : RationalLimits w) (t : ℝ) :
    ∀ᶠ n in atTop, w (nearRight t n) = h.path t := by
  obtain ⟨u,hu,ht⟩ := h.right t
  exact (nearRight_lt hu).mono fun n hn =>
    ht _ (nearRight_spec t n).1 (nearRight_spec t n).2.1 hn

theorem rational_limits_of_changes
    (h : ∀ m : ℕ, ∃ n, FiniteChanges w (rationalTimes ∩ Set.Icc (-(m:ℝ)) m) n) :
    RationalLimits w := by
  constructor
  · intro t
    obtain ⟨m,hm⟩ := exists_nat_gt |t|
    obtain ⟨n,hn⟩ := h m
    obtain ⟨u,hu,z,hz⟩ := hn.right t
    have ht := abs_lt.mp hm
    refine ⟨min u m,lt_min hu ht.2,z,fun r hr htr hru => ?_⟩
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hru
    exact hz r ⟨hr,(ht.1.trans htr).le,h2.le⟩ htr h1
  · intro t
    obtain ⟨m,hm⟩ := exists_nat_gt |t|
    obtain ⟨n,hn⟩ := h m
    obtain ⟨u,hu,z,hz⟩ := hn.left t
    have ht := abs_lt.mp hm
    refine ⟨max u (-(m:ℝ)),max_lt hu ht.1,z,fun r hr hur hrt => ?_⟩
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hur
    exact hz r ⟨hr,h2.le,(hrt.trans ht.2).le⟩ h1 hrt

theorem RawChain.rational_limits {B Ω : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → S} (h : RawChain ℓ μ X) :
    ∀ᵐ w ∂μ, RationalLimits (fun t => X t w) := by
  classical
  have hc : ∀ m : ℕ, ∀ᵐ w ∂μ, ∃ n,
      FiniteChanges (fun t => X t w) (rationalTimes ∩ Set.Icc (-(m:ℝ)) m) n :=
    fun m => h.changes_ae ((Set.countable_range _).mono Set.inter_subset_left)
      (neg_le_self (by positivity)) Set.inter_subset_right
  exact (ae_all_iff.mpr hc).mono fun _ hw => rational_limits_of_changes hw

end Kawasaki.JumpSystem
