import Kawasaki.PastApproximation

/-! An adapted version on the original filtration and its martingale property, obtained by L¹ convergence at each time. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {M : ℝ → Ω → ℝ} {U : ℝ → ℝ → Ω → ℝ} {w : Ω} {t a T C : ℝ}
variable {F G : ℝ → Ω → ℝ} {X Y : ℝ → ℝ → Ω → ℝ} {q : ℝ}

def pastLift (T : ℝ) (X : ℝ → ℝ → Ω → ℝ) (t : ℝ) (w : Ω) :=
  limsup (fun n : ℕ => X (-(n:ℝ)) (min t T) w) atTop

namespace UniformPast
variable {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›}

theorem lift_eq (h : UniformPast μ T X F) :
    ∀ᵐ w ∂μ, ∀ t, pastLift T X t w = F (min t T) w := by
  filter_upwards [h.uniform] with w hw t
  exact ((hw.tendsto_at (min_le_right t T)).comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).limsup_eq

theorem lift (h : UniformPast μ T X F) : UniformPast μ T X (pastLift T X) := by
  have he := h.lift_eq
  obtain ⟨Z,hz,hg⟩ := h
  refine ⟨Z,hz,?_⟩
  filter_upwards [he,hg] with w hw h'
  obtain ⟨hv,D,hd,hb⟩ := h'
  refine ⟨hv.congr' ?_,D,hd,fun a ha => ⟨(hb a ha).1,fun t ht => ?_⟩⟩
  · filter_upwards [eventually_le_atBot T] with t ht
    rw [hw,min_eq_left ht]
  rw [hw,min_eq_left ht]
  exact (hb a ha).2 t ht

theorem fixed [IsFiniteMeasure μ] (h : UniformPast μ T X F)
    (hm : ∀ a t, AEStronglyMeasurable (X a t) μ) (ht : t ≤ T) (hq : 0 < q) :
    (∀ a ≤ T, AllLp μ (X a t - F t)) ∧
    Tendsto (fun a => eLpNorm (X a t - F t) (ENNReal.ofReal q) μ) atBot (𝓝 0) := by
  have hv := h.time hm ht
  have hh := h.uniform
  obtain ⟨Z,hi,he⟩ := h
  apply eLp_vanish hi (fun a _ => (hm a t).sub hv) _ _ hq
  · filter_upwards [he] with w hw a ha
    obtain ⟨D,_,hd⟩ := hw.2
    exact ((hd a ha).2 t ht).trans (hd a ha).1
  filter_upwards [hh] with w hw
  simpa only [sub_self] using (hw.tendsto_at ht).sub_const (F t w)

theorem martingale [IsFiniteMeasure μ] (h : UniformPast μ T X F)
    (hm : ∀ a, Martingale (X a) 𝓕 μ) : Martingale (pastLift T X) 𝓕 μ := by
  let Y := pastLift T X
  have ha : StronglyAdapted 𝓕 Y := by
    intro t
    apply Measurable.stronglyMeasurable
    exact Measurable.limsup (f := fun n : ℕ => X (-(n:ℝ)) (min t T)) fun n =>
      (((hm _).stronglyAdapted _).mono (𝓕.mono (min_le_left _ _))).measurable
  have hx (a t : ℝ) : AEStronglyMeasurable (X a t) μ := (hm a).integrable t |>.aestronglyMeasurable
  have hy t : pastLift T X (min t T) = Y t := by funext w; simp [Y,pastLift]
  have hi (t : ℝ) : Integrable (Y t) μ := by
    have hv := ((h.lift.fixed hx (min_le_right t T) one_pos).1 T le_rfl).integrable
    rw [hy] at hv
    simpa only [sub_sub_cancel] using ((hm T).integrable (min t T)).sub hv
  have hv (t : ℝ) (s : Set Ω) : Tendsto (fun a => ∫ w in s, X a (min t T) w ∂μ)
      atBot (𝓝 (∫ w in s, Y t w ∂μ)) := by
    have hz := (h.lift.fixed hx (min_le_right t T) one_pos).2
    rw [hy,ENNReal.ofReal_one] at hz
    exact tendsto_setIntegral_of_L1' _ (hi t)
      (Eventually.of_forall fun a => (hm a).integrable _) hz s
  refine ⟨ha,fun t u htu => (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t)
    (hi u) (fun _ _ _ => (hi t).integrableOn) ?_ (ha t).aestronglyMeasurable).symm⟩
  intro s hs _
  rcases le_total t T with ht|ht
  · apply tendsto_nhds_unique (hv t s)
    apply (hv u s).congr
    intro a
    exact ((hm a).setIntegral_eq (min_le_min_right T htu) (by rwa [min_eq_left ht])).symm
  rw [← hy t,← hy u,min_eq_right ht,min_eq_right (ht.trans htu)]

end UniformPast

end Kawasaki

