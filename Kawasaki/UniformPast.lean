import Kawasaki.SimplexMaximal

/-! A pathwise majorant for uniform truncation at the left endpoint, stable under finite linear combinations. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {M : ℝ → Ω → ℝ} {U : ℝ → ℝ → Ω → ℝ} {w : Ω} {t a T C : ℝ}
variable {F G : ℝ → Ω → ℝ} {X Y : ℝ → ℝ → Ω → ℝ} {q : ℝ}

def UniformPast (μ : Measure Ω) (T : ℝ) (X : ℝ → ℝ → Ω → ℝ) (F : ℝ → Ω → ℝ) : Prop :=
  ∃ Z : Ω → ℝ, AllLp μ Z ∧ ∀ᵐ w ∂μ, Tendsto (fun t => F t w) atBot (𝓝 0) ∧
    ∃ D : ℝ → ℝ, Tendsto D atBot (𝓝 0) ∧
      ∀ a ≤ T, D a ≤ Z w ∧ ∀ t ≤ T, |X a t w - F t w| ≤ D a

namespace UniformPast

theorem combine [IsFiniteMeasure μ] {ι : Type} [Fintype ι] {X : ι → ℝ → ℝ → Ω → ℝ}
    {F : ι → ℝ → Ω → ℝ} (h : ∀ i, UniformPast μ T (X i) (F i)) (c : ι → ℝ) :
    UniformPast μ T (fun a t w => ∑ i, c i * X i a t w) (fun t w => ∑ i, c i * F i t w) := by
  choose Z hi he using h
  refine ⟨_,AllLp.finset (u := fun i w => |c i| * Z i w) univ
    (fun i _ => (AllLp.const _).mul (hi i)),?_⟩
  filter_upwards [ae_all_iff.mpr he] with w hw
  choose D hd hb using fun i => (hw i).2
  constructor
  · simpa only [mul_zero,sum_const_zero] using tendsto_finset_sum univ
      (fun i _ => ((hw i).1).const_mul (c i))
  refine ⟨fun a => ∑ i, |c i| * D i a,?_,fun a ha =>
    ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i _ ha).1 (abs_nonneg _),
     fun t ht => ?_⟩⟩
  · simpa only [mul_zero,sum_const_zero] using tendsto_finset_sum univ
      (fun i _ => (hd i).const_mul |c i|)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ((hb i a ha).2 _ ht) (abs_nonneg _)

theorem congr (h : UniformPast μ T X F)
    (he : ∀ a ≤ T, ∀ t ≤ T, ∀ w, Y a t w = X a t w) : UniformPast μ T Y F := by
  obtain ⟨Z,hi,hZ⟩ := h
  refine ⟨Z,hi,?_⟩
  filter_upwards [hZ] with w hw
  obtain ⟨hv,D,hd,hb⟩ := hw
  exact ⟨hv,D,hd,fun a ha => ⟨(hb a ha).1,fun t ht => by
    rw [he a ha t ht]; exact (hb a ha).2 t ht⟩⟩

theorem uniform (h : UniformPast μ T X F) :
    ∀ᵐ w ∂μ, TendstoUniformlyOn (fun a t => X a t w) (fun t => F t w) atBot (Set.Iic T) := by
  obtain ⟨_,_,he⟩ := h
  filter_upwards [he] with w hw
  obtain ⟨_,D,hd,hb⟩ := hw
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_le_atBot T,hd.eventually (gt_mem_nhds hε)] with a ha ha' t ht
  rw [dist_comm,Real.dist_eq]
  exact ((hb a ha).2 t ht).trans_lt ha'

theorem maximal (h : UniformPast μ T X F) (hr : ∀ a ≤ T, RegularOn (X a) a T)
    (hi : ∀ a ≤ T, MemLp (peak (X a) a T) p μ ∧ lpNorm (peak (X a) a T) p μ ≤ C) :
    (∀ᵐ w ∂μ, PastBounded F T w) ∧ MemLp (pastPeak F T) p μ ∧ lpNorm (pastPeak F T) p μ ≤ C := by
  obtain ⟨_,_,he⟩ := h
  have hp : ∀ᵐ w ∂μ, PastBounded F T w ∧
      Tendsto (fun a => peak (X a) a T w) atBot (𝓝 (pastPeak F T w)) := by
    filter_upwards [he] with w hw
    obtain ⟨hv,_,hd,hb⟩ := hw
    exact peak_to_past hr hv hd fun a ha t ht => (hb a ha).2 t ht.2
  exact ⟨hp.mono fun _ hh => hh.1, past_lp_limit (f := fun a => peak (X a) a T)
    hi (hp.mono fun _ hh => hh.2)⟩

end UniformPast

end Kawasaki

