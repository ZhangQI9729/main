import Kawasaki.TerminalIncrement

/-! Integrability and adaptedness on the entire time line. -/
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

theorem load_zero (ha : Stable K Q θ) (δ : ℝ) (u : Grid N → ℝ) (T : ℝ) :
    Tendsto (terminalLoad K Q θ δ u T) atBot (𝓝 0) := by
  have hc : Continuous (loading K δ) := by unfold loading Kac.apply; fun_prop
  simpa only [show loading K δ 0 = 0 by ext; simp [loading,Kac.apply]] using
    (hc.tendsto 0).comp (backward_zero ha u T)

theorem marker_bound (Ω : Type) (hk : K.TranslationInvariant) (ha : Stable K Q θ)
    (δ : ℝ) (u : Grid N → ℝ) (T : ℝ) :
    ∃ L, 0 ≤ L ∧ MarkBound (terminalMark Ω K Q θ δ u T) L := by
  obtain ⟨b,hb⟩ := eventually_atBot.mp ((load_zero ha δ u T).norm.eventually
    (ge_mem_nhds (show ‖(0 : Grid N → ℝ)‖ < 1 by simp)))
  obtain ⟨C,hC⟩ := isCompact_Icc (a := b) (b := T) |>.exists_bound_of_continuousOn
    (load_cont hk Q θ δ u T).continuousOn
  refine ⟨max 1 C,zero_le_one.trans (le_max_left _ _),fun t w x => ?_⟩
  rw [terminalMark,← norm_eq_abs]
  apply (norm_le_pi_norm _ _).trans
  rcases le_total (min t T) b with ht|ht
  · exact (hb _ ht).trans (le_max_left _ _)
  exact (hC _ ⟨ht,min_le_right _ _⟩).trans (le_max_right _ _)

omit [IsProbabilityMeasure μ] in
theorem marker_pred (𝓕 : Filtration ℝ mΩ) (hk : K.TranslationInvariant)
    (Q θ δ : ℝ) (u : Grid N → ℝ) (T a : ℝ) :
    PredictableMark 𝓕 a (terminalMark Ω K Q θ δ u T) := by
  intro x
  apply (pred_iff _ _ _).mpr
  exact predictable_continuous (fun _ => stronglyMeasurable_const) (fun _ =>
    (continuous_apply x).comp ((load_cont hk Q θ δ u T).comp (continuous_id.min continuous_const))) _

variable (k : Scale K β θ Q δ m c B)
include h k

theorem uniform_noise (u : Grid N → ℝ) (T : ℝ) :
    ∃ L, 0 < L ∧ ∀ t w, |terminalM K β Q θ δ X u T t w| ≤
      mass (backward K Q θ u T (min t T)) * L := by
  have hy := driven h k.invariant k.stable (k.sector.trans_lt (by norm_num)) δ
  obtain ⟨C,_,hc⟩ := hy.bounded
  obtain ⟨L,hl⟩ := (Set.finite_univ (α := Config (Grid N))).isCompact.prod
    (isCompact_closedBall (0 : Grid N → ℝ) C) |>.exists_bound_of_continuousOn
      (noise_cont K δ).continuousOn
  refine ⟨max 1 L,zero_lt_one.trans_le (le_max_left _ _),fun t w => ?_⟩
  apply (mass_eval _ _).trans
  apply mul_le_mul_of_nonneg_left _ (mass_pos _)
  exact (hl _ ⟨Set.mem_univ _,by rw [Metric.mem_closedBall,dist_zero_right]; exact hc _ _⟩).trans
    (le_max_right _ _)

theorem terminal_control (u : Grid N → ℝ) (T : ℝ) :
    StronglyAdapted h.past (terminalM K β Q θ δ X u T) ∧
    ∀ t, AllLp μ (terminalM K β Q θ δ X u T t) := by
  have hy := driven h k.invariant k.stable (k.sector.trans_lt (by norm_num)) δ
  have he : StronglyAdapted h.past (terminalM K β Q θ δ X u T) :=
    fun t => ((project_cont K δ _).measurable.comp
      ((h.adapted_state (min_le_left t T)).prodMk
        ((hy.adapted _).mono (h.past.mono (min_le_left t T)) le_rfl))).stronglyMeasurable
  obtain ⟨L,_,hl⟩ := uniform_noise h k u T
  exact ⟨he,fun t _ _ => MemLp.of_bound
    ((he t).mono (h.past.le t)).aestronglyMeasurable _
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hl t w)⟩

omit [IsProbabilityMeasure μ] in
theorem bracket_adapted (u : Grid N → ℝ) (T : ℝ) :
    StronglyAdapted h.past (fun t w => terminalBracket K β Q θ δ X u T w t) := by
  intro t
  let F (w : Ω) (r : ℝ) := K.auxBracket β Q (X (min r t) w) (terminalLoad K Q θ δ u T r)
  have hl : Measurable[(h.past t).prod inferInstance]
      (fun p : Ω × ℝ => terminalLoad K Q θ δ u T p.2) :=
    (load_cont k.invariant Q θ δ u T).measurable.comp measurable_snd
  have hj : Measurable[(h.past t).prod inferInstance] (Function.uncurry F) := by
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun x _ =>
      Finset.measurable_fun_sum _ fun y _ => ?_)
    exact (h.progressive t (fun σ => K.auxRate β σ x y)).mul
      ((((measurable_pi_apply x).comp hl).sub ((measurable_pi_apply y).comp hl)).pow_const _)
  have he : (fun w => terminalBracket K β Q θ δ X u T w t) =
      (fun w => ∫ s in Set.Iic (min t T), F w s) := by
    funext w
    apply setIntegral_congr_fun measurableSet_Iic
    intro s hs
    simp only [F,min_eq_left ((Set.mem_Iic.mp hs).trans (min_le_left _ _)),bracketRate]
  dsimp only
  rw [he]
  letI : MeasurableSpace Ω := h.past t
  exact hj.stronglyMeasurable.integral_prod_right'

theorem bracket_control (u : Grid N → ℝ) (T t : ℝ) :
    AllLp μ (fun w => terminalBracket K β Q θ δ X u T w t) := by
  obtain ⟨L,hl⟩ := all_brackets k
  have hi := (backward_variance k.invariant k.stable u T).1.const_mul L
  refine fun _ _ => MemLp.of_bound (bracket_measurable h k u T t).aestronglyMeasurable
    (∫ s in Set.Iic (min t T), L * (2*energy (K.apply (backward K Q θ u T s)))) ?_
  refine ae_of_all _ fun w => ?_
  let f := bracketRate K β Q θ δ X u T w
  have hn s : 0 ≤ f s := bracket_pos _ _ hQ _ _
  change ‖∫ s in Set.Iic (min t T), f s‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg hn)]
  have hs := Set.Iic_subset_Iic.mpr (min_le_right t T)
  exact integral_mono ((bracket_integrable h k u T w).mono_set hs)
    (IntegrableOn.mono_set hi hs) fun _ => hl _ _

omit [IsProbabilityMeasure μ] in
theorem bracket_pred (u : Grid N → ℝ) (T a : ℝ) :
    Pred h.past a (fun t w => terminalBracket K β Q θ δ X u T w t) :=
  (pred_iff _ _ _).mpr (predictable_continuous (bracket_adapted h k u T)
    (fun w => cumul_cont (bracket_integrable h k u T w)) a)

end Kawasaki.Auxiliary
