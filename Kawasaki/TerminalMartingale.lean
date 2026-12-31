import Kawasaki.CenteredSquares

/-! The integral from the infinite past in e:termrow. The process is
stopped at the terminal time, so the martingale assertions are on ℝ. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
open Chaos
variable {B D r a b q : ℝ} {u v : Grid N → ℝ} {p : ℕ}
    (h : Chain (K.auxStationary β hQ m hm hp) μ X)

theorem cumul_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Iic T)) :
    Tendsto (cumul T f) atBot (𝓝 0) := by
  have he := (intervalIntegral_tendsto_integral_Iic T hf tendsto_id).const_sub
    (∫ s in Set.Iic T, f s)
  rw [sub_self] at he
  apply he.congr'
  filter_upwards [eventually_le_atBot T] with s hs
  simp only [id_eq,cumul,min_eq_left hs,← intervalIntegral.integral_Iic_sub_Iic
    (hf.mono_set (Set.Iic_subset_Iic.mpr hs)) hf,sub_sub_cancel]

variable (k : Scale K β θ Q δ m c B)
include h k

theorem terminal_martingale (u : Grid N → ℝ) (T : ℝ) :
    let M := terminalM K β Q θ δ X u T
    let A t w := terminalBracket K β Q θ δ X u T w t
    Martingale M h.past μ ∧ (∀ t, MemLp (M t) 2 μ) ∧
    Martingale (fun t w => M t w ^ 2 - A t w) h.past μ ∧
    (∀ a, Pred h.past a A) ∧ (∀ w, Continuous (fun t => A t w)) ∧
    ∀ w, Tendsto (fun t => A t w) atBot (𝓝 0) := by
  intro M A
  obtain ⟨ha,hl⟩ := terminal_control h k u T
  have hi t := hl t 2 (by norm_num)
  have hm := centered_marts ha (bracket_adapted h k u T) hi
    (fun t => (bracket_control h k u T t).integrable) (centered_terminal h k u T)
  exact ⟨hm.1,hi,hm.2,bracket_pred h k u T,fun w =>
    cumul_cont (bracket_integrable h k u T w),fun w => cumul_zero (bracket_integrable h k u T w)⟩

theorem terminal_zero (u : Grid N → ℝ) (T : ℝ) (w : Ω) :
    Tendsto (fun t => terminalM K β Q θ δ X u T t w) atBot (𝓝 0) := by
  obtain ⟨L,_,hb⟩ := uniform_noise h k u T
  have he := (((mass_cont N).tendsto _).comp (backward_zero k.stable u T)).mul_const L
  rw [show mass (0 : Grid N → ℝ) = 0 by simp [mass],zero_mul] at he
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_le_atBot T] with t ht
  simpa only [min_eq_left ht,norm_eq_abs,Function.comp_apply] using hb t w

theorem terminal_integral (u : Grid N → ℝ) (T : ℝ) :
    ∀ᵐ w ∂μ, ∀ t ≤ T, Tendsto (fun a =>
      h.compensated exchangeMark (spinMark (terminalMark Ω K Q θ δ u T)) a t w)
      atBot (𝓝 (terminalM K β Q θ δ X u T t w)) := by
  have ha : ∀ᵐ w ∂μ, ∀ a : ℝ, h.Admissible a w := by
    have he : ∀ᵐ w ∂μ, ∀ n : ℕ, h.Admissible (-(n:ℝ)) w :=
      ae_all_iff.mpr fun n => h.allowed (K.aux_runs _ _ _ _ _ _)
    exact he.mono fun w hw a => by
      obtain ⟨n,hn⟩ := exists_nat_gt (-a)
      exact fun s hs => hw n s (by linarith)
  filter_upwards [terminal_increments h k u T,ha] with w hw hw' t ht
  have he := (terminal_zero h k u T w).const_sub (terminalM K β Q θ δ X u T t w)
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_le_atBot t] with a ha
  exact (hw _ _ ha ht).trans (Kac.spinIntegral_eq h _ _ _ (hw' a))

theorem terminal_paths (u : Grid N → ℝ) (T : ℝ) (w : Ω) :
    let M t := terminalM K β Q θ δ X u T t w
    (∀ t, ContinuousWithinAt M (Set.Ici t) t) ∧
    ∀ t, ∃ z, Tendsto M (𝓝[<] t) (𝓝 z) := by
  intro M
  let Y := remainder K β θ Q δ X
  let F (σ : Config (Grid N)) (t : ℝ) :=
    project K δ (backward K Q θ u T (min t T)) (σ,Y (min t T) w)
  have hy := driven h k.invariant k.stable (k.sector.trans_lt (by norm_num)) δ
  have hc σ : Continuous (F σ) := by
    have hv := (backward_cont k.invariant Q θ u T).comp (continuous_id.min (continuous_const (y := T)))
    have hd : Continuous (fun t => noise K δ (σ,Y (min t T) w)) :=
      (noise_cont _ _).comp (continuous_const.prodMk
        ((hy.continuous w).comp (continuous_id.min (continuous_const (y := T)))))
    exact continuous_finset_sum _ fun x _ => ((continuous_apply x).comp hv).mul
      ((continuous_apply x).comp hd)
  constructor
  · intro t
    obtain ⟨s,hs,he⟩ := (h.regular w).clip T t
    refine (hc (X (min t T) w)).continuousWithinAt.congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with r hr hr'
    exact congrArg (fun σ => F σ r) (he r hr hr')
  intro t
  obtain ⟨s,hs,z,he⟩ := (h.regular w).2 t
  rcases le_or_gt t T with ht|ht
  · refine ⟨F z t,((hc z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs)] with r hr hr'
    have hr'' := Set.mem_Iio.mp hr
    exact congrArg (fun σ => F σ r) (show z = X (min r T) w by
      rw [min_eq_left (hr''.le.trans ht)]; exact (he r hr' hr).symm)
  refine ⟨F (X T w) t,((hc _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with r hr
  exact congrArg (fun σ => F σ r) (congrArg (fun x => X x w) (min_eq_right (le_of_lt hr)).symm)

end Kawasaki.Auxiliary
