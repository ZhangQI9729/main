import Kawasaki.WeakLimit
import Kawasaki.ModulusTightness

/-! Every weak subsequential limit satisfying the ordinary asymptotic
modulus estimate is supported on continuous paths. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {E : Type} [MetricSpace E] {T : ℝ}

def DPath.osc (T : ℝ) (E : Type) [MetricSpace E] (δ r : ℝ) : Set (DPath T E) :=
  {f | ∃ t s, dist t s < δ ∧ r < dist (f t) (f s)}

theorem DPath.open_osc (δ r : ℝ) : IsOpen (osc T E δ r) := by
  apply Metric.isOpen_iff.mpr
  rintro f ⟨t,s,ht,hs⟩
  let a := min ((δ-dist t s)/2) ((dist (f t) (f s)-r)/2)
  have ha : 0 < a := lt_min (half_pos (sub_pos.mpr ht)) (half_pos (sub_pos.mpr hs))
  refine ⟨a,ha,fun g hg => ?_⟩
  obtain ⟨e,he⟩ := match_lt (f := f) (g := g) ((dist_comm _ _).trans_lt (Metric.mem_ball.mp hg))
  refine ⟨e t,e s,?_,?_⟩
  · have h1 := (lt_min_iff.mp (he t).1).1
    rw [dist_comm] at h1
    linarith [dist_triangle (e t) t (e s),dist_triangle t s (e s),(lt_min_iff.mp (he s).1).1]
  · have h2 := (lt_min_iff.mp (he s).2).2
    rw [dist_comm] at h2
    linarith [dist_triangle (f t) (g (e t)) (f s),dist_triangle (g (e t)) (g (e s)) (f s),
      (lt_min_iff.mp (he t).2).2]

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type} [MeasurableSpace Ω']
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure Ω'} [IsProbabilityMeasure P]
    {Y : ∀ n, ℝ → Ω n → E} {Z : ∀ n, Ω n → DPath T E} {W : Ω' → DPath T E}

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Modulus.subseq (h : Modulus μ Y T) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Modulus (Ω := fun n => Ω (φ n)) (fun n => μ (φ n)) (fun n => Y (φ n)) T := by
  intro r hr η hη
  obtain ⟨δ,hd,he⟩ := h r hr η hη
  exact ⟨δ,hd,hφ.eventually he⟩

theorem Modulus.small_ae (h : Modulus μ Y T) (hz : Represents Y Z)
    (hl : WeakLimit μ Z P W) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂P, ∃ δ : ℝ, 0 < δ ∧ W w ∉ DPath.osc T E δ r := by
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro η hη
  rw [zero_add]
  obtain ⟨δ,hd,he⟩ := h _ hr _ hη
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (hl.open_bound (DPath.open_osc δ r) hη.le ?_)
  · intro w hw
    by_contra hw'
    exact hw ⟨δ,hd,hw'⟩
  filter_upwards [he] with n hn
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hn
  rintro w ⟨t,s,ht,hs⟩
  rw [hz,hz] at hs
  exact ⟨t,t.property,s,s.property,by rw [Subtype.dist_eq,Real.dist_eq] at ht; exact ht.le,hs⟩

theorem Modulus.continuous_limit (h : Modulus μ Y T) (hz : Represents Y Z)
    (hl : WeakLimit μ Z P W) : ∀ᵐ w ∂P, Continuous (W w).val := by
  have he (k : ℕ) := h.small_ae hz hl (r := 1/((k:ℝ)+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr he] with w hw
  apply UniformContinuous.continuous
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ,hδ,h⟩ := hw k
  refine ⟨δ,hδ,fun {t s} ht => lt_of_le_of_lt (le_of_not_gt ?_) hk⟩
  exact fun hh => h ⟨t,s,ht,hh⟩

end Kawasaki
