import Kawasaki.TerminalControl

/-! From the two centered conditional increment identities to a
martingale and its predictable quadratic compensator. -/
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

theorem centered_marts {𝓕 : Filtration ℝ mΩ} {M A : ℝ → Ω → ℝ}
    (hm : StronglyAdapted 𝓕 M) (ha : StronglyAdapted 𝓕 A)
    (hi : ∀ t, MemLp (M t) 2 μ) (hj : ∀ t, Integrable (A t) μ)
    (he : ∀ s t : ℝ, s ≤ t → μ[M t - M s | 𝓕 s] =ᵐ[μ] 0 ∧
      μ[(M t - M s)^2 - (A t - A s) | 𝓕 s] =ᵐ[μ] 0) :
    Martingale M 𝓕 μ ∧ Martingale (fun t => M t ^ 2 - A t) 𝓕 μ := by
  have hu t := (hi t).integrable (by norm_num)
  have hv t : Integrable (M t^2 - A t) μ := (hi t).integrable_sq.sub (hj t)
  have hcond {f g : Ω → ℝ} {s : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
      (hm' : StronglyMeasurable[𝓕 s] g) (hh : μ[f-g | 𝓕 s] =ᵐ[μ] 0) :
      μ[f | 𝓕 s] =ᵐ[μ] g := by
    have hl := condExp_sub hf hg (𝓕 s)
    rw [condExp_of_stronglyMeasurable (𝓕.le s) hm' hg] at hl
    filter_upwards [hl,hh] with w hw hz
    exact sub_eq_zero.mp (hw.symm.trans hz)
  refine ⟨⟨hm,fun s t hst => hcond (hu t) (hu s) (hm s) (he s t hst).1⟩,
    fun t => ((hm t).pow 2).sub (ha t),?_⟩
  intro s t hst
  apply hcond (hv t) (hv s) (((hm s).pow 2).sub (ha s))
  let d := M t-M s
  let f := d^2-(A t-A s)
  let g := M s * d
  have hd : MemLp d 2 μ := (hi t).sub (hi s)
  have hf : Integrable f μ := hd.integrable_sq.sub ((hj t).sub (hj s))
  have hg : Integrable g μ := (hi s).integrable_mul hd
  have hcg : μ[g | 𝓕 s] =ᵐ[μ] 0 := by
    apply (condExp_mul_of_stronglyMeasurable_left (hm s) hg
      (hd.integrable (by norm_num))).trans
    filter_upwards [(he s t hst).1] with w hw
    rw [Pi.mul_apply,show μ[d | 𝓕 s] w = 0 from hw,mul_zero]; rfl
  have hcf : μ[f | 𝓕 s] =ᵐ[μ] 0 := (he s t hst).2
  rw [show M t^2 - A t - (M s^2 - A s) = f + g + g by unfold f g d; ring]
  filter_upwards [condExp_add (hf.add hg) hg (𝓕 s),condExp_add hf hg (𝓕 s),hcg,hcf]
    with w hw hx hy hz
  simp only [hw,Pi.add_apply,hx,hy,hz,Pi.zero_apply,add_zero]

variable (k : Scale K β θ Q δ m c B)
include h k

omit [IsProbabilityMeasure μ] in
theorem bracket_increment (u : Grid N → ℝ) (hab : a ≤ b) (hb : b ≤ T) (w : Ω) :
    terminalBracket K β Q θ δ X u T w b - terminalBracket K β Q θ δ X u T w a =
      (K.auxSystem β hQ).compensating X exchangeMark
        (fun s z i => spinMark (terminalMark Ω K Q θ δ u T) s z i ^ 2) a b w := by
  rw [terminalBracket,cumul_diff (bracket_integrable h k u T w) hab hb,
    Kac.spin_charge_path h (terminalMark Ω K Q θ δ u T)]
  apply integral_congr_ae
  filter_upwards [h.pre_time a b w,ae_restrict_mem measurableSet_Ioc] with t he ht
  simp only [terminalMark,min_eq_left (ht.2.trans hb),he,bracketRate]

theorem centered_terminal (u : Grid N → ℝ) (T a b : ℝ) (hab : a ≤ b) :
    let M := terminalM K β Q θ δ X u T
    let A t w := terminalBracket K β Q θ δ X u T w t
    μ[M b - M a | h.past a] =ᵐ[μ] 0 ∧
    μ[(M b - M a)^2 - (A b - A a) | h.past a] =ᵐ[μ] 0 := by
  intro M A
  rcases le_total T a with ha|ha
  · have hm : M b = M a := by funext w; simp [M,terminalM,min_eq_right ha,min_eq_right (ha.trans hab)]
    have hg : A b = A a := by simp [A,terminalBracket,cumul,min_eq_right ha,min_eq_right (ha.trans hab)]
    simp [hm,hg]
  let F := terminalMark Ω K Q θ δ u T
  let W := h.compensated exchangeMark (spinMark F) a
  let V := (K.auxSystem β hQ).compensating X exchangeMark (fun t w i => spinMark F t w i^2) a
  obtain ⟨L,hl,hf⟩ := marker_bound Ω k.invariant k.stable δ u T
  obtain ⟨hw,_,he,hv,_⟩ := Kac.spin_martingale h
    (marker_pred h.past k.invariant Q θ δ u T a) hl hf (K.aux_runs β hQ m hm hp _)
  have hs := le_min hab ha
  have heq : M b - M a =ᵐ[μ] W (min b T) := by
    filter_upwards [he,terminal_increments h k u T] with w hw' hi
    have hm' : M (min b T) w = M b w := by simp [M,terminalM]
    rw [Pi.sub_apply,← hm',hi a _ hs (min_le_right _ _),hw']
  have hV : A b - A a = V (min b T) := by
    funext w
    have hg : A (min b T) w = A b w := by simp [A,terminalBracket,cumul]
    rw [Pi.sub_apply,← hg]
    exact bracket_increment h k u hs (min_le_right b T) w
  have hW₀ : W a = 0 := h.compensated_before _ _ le_rfl
  constructor
  · exact (condExp_congr_ae heq).trans ((hw.condExp_ae_eq hs).trans (EventuallyEq.of_eq hW₀))
  have h₀ : (fun w => W a w ^ 2 - V a w) = 0 := by
    funext w
    rw [hW₀,Pi.zero_apply,show V a w = 0 from compensating_before _ _ _ _ le_rfl w]
    norm_num
  rw [hV]
  have heq' : (M b - M a)^2 - V (min b T) =ᵐ[μ]
      (fun w => W (min b T) w ^ 2 - V (min b T) w) := by
    filter_upwards [heq] with w hw'
    rw [Pi.sub_apply,Pi.pow_apply,hw']
  exact (condExp_congr_ae heq').trans
    ((hv.condExp_ae_eq hs).trans (EventuallyEq.of_eq h₀))

end Kawasaki.Auxiliary
