import Kawasaki.PastSumPath

/-! Equation (Dbound). The uncompensated jump squares compared to the deterministic variance, uniformly over the entire half-line. -/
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

open JumpSystem.Chain

def qvError (θ δ : ℝ) (u : Grid N → ℝ) (T t : ℝ) (w : Ω) :=
  h.sumFromPast exchangeMark (jumpPower (rowMark Ω K Q θ δ u T) 2) t w -
    prediction K Q θ u T t

variable {ρ : Plane → ℝ}

def qvCost (H : Cutoff ρ) (D r B c q : ℝ) :=
  4*B*noiseMaxPrice B q + tvCost H D r B c q

theorem sqrt_width (N : ℕ) : √(width N) ≤ width N := by
  have hw := width_one N
  exact (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)

section
variable (k : Scale K β θ Q δ m c B)
include h k

omit [IsProbabilityMeasure μ] in
theorem bracket_tv_controls (u : Grid N → ℝ) (w : Ω) (ht : t ≤ T) :
    |terminalBracket K β Q θ δ X u T w t - prediction K Q θ u T t| ≤
      bracketTV K β Q θ δ X u T w := by
  let f := terminalBracket K β Q θ δ X u T w - prediction K Q θ u T
  have hg := bracket_integrable h k u T w
  have hj := (backward_variance k.invariant k.stable u T).1
  have he := cumul_variation (hg.sub hj)
  rw [cumul_sub hg hj] at he
  have hv : BoundedVariationOn f (Set.Iic T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  have hz : Tendsto f atBot (𝓝 0) := by
    have hh := (cumul_zero hg).sub (cumul_zero hj)
    rw [sub_zero] at hh; exact hh
  have hl := (tendsto_const_nhds (x := f t)).dist hz
  rw [dist_zero_right,norm_eq_abs] at hl
  exact le_of_tendsto hl ((eventually_le_atBot T).mono fun _ ha => hv.dist_le ht ha)

theorem row_power_sum (u : Grid N → ℝ) (T : ℝ) (j : ℕ) (hj : j = 2 ∨ j = 3) :
    let F := jumpPower (rowMark Ω K Q θ δ u T) j
    (∀ᵐ w ∂μ, h.sumsAt exchangeMark F T w) ∧
    ∀ t ≤ T, AEStronglyMeasurable (h.sumFromPast exchangeMark F t) μ := by
  intro F
  obtain ⟨L,hL,hb⟩ := marker_bound Ω k.invariant k.stable δ u T
  have he : MarkBound F ((4*L)^j) := by
    intro t w i
    rw [show F t w i = (rowMark Ω K Q θ δ u T t w i)^j by rfl,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (spinMark_bound hb _ _ _) _
  have hs : ∀ᵐ w ∂μ, h.sumsAt exchangeMark F T w := by
    filter_upwards [row_squares h k u T] with w hw
    have hg := h.past_powers exchangeMark (by positivity) (spinMark_bound hb) hw le_rfl
    rcases hj with rfl | rfl
    · exact hg.1
    exact hg.2.1
  exact ⟨hs,fun _ ht => h.sum_measurable exchangeMark (fun a i =>
    (row_pred k.invariant h.past Q θ δ u T a i).comp (continuous_id.pow j).measurable)
      he (Kac.aux_runs _ _ _ _ _ _) hs ht⟩
end

variable (k : Critical K β Q δ m c B D r C)
include h k

theorem Dbound (H : Cutoff ρ) (hq : 2 ≤ q) (x : Grid N)
    (hu : u = pointRow x ∨ ∃ J : ℝ, 1 ≤ J ∧ u = cutRow ρ J x) (T : ℝ) :
    let E := qvError h 1 δ u T
    (∀ᵐ w ∂μ, PastBounded E T w) ∧ MemLp (pastPeak E T) (ENNReal.ofReal q) μ ∧
      lpNorm (pastPeak E T) (ENNReal.ofReal q) μ ≤ qvCost H D r B c q * δ * width N^7 := by
  intro E
  let M := squareM h 1 δ u T
  let A := bracketTV K β Q 1 δ X u T
  have hp : 1 ≤ q := by linarith
  obtain ⟨hb,hi,hl⟩ := square_peak h k.toScale (terminal_band H x hu) hq T
  obtain ⟨hg,hc⟩ := auxbracket h k H hp x hu T
  obtain ⟨hs,hm⟩ := row_power_sum h k.toScale u T 2 (.inl rfl)
  have he : ∀ᵐ w ∂μ, ∀ t ≤ T, |E t w| ≤ (pastPeak M T + A) w := by
    filter_upwards [hb] with w hw t ht
    let J := terminalBracket K β Q 1 δ X u T w t
    have hd : E t w = M t w + (J - prediction K Q 1 u T t) := by
      simp only [E,M,J,qvError,squareM]; ring
    rw [hd]
    exact (abs_add_le _ _).trans (add_le_add (hw.le ht) (bracket_tv_controls h k.toScale u w ht))
  obtain ⟨hu',hi',hl'⟩ := pastPeak_dominate (hi.add (hg _ ENNReal.ofReal_ne_top))
    (fun _ ht => (hm _ ht).sub aestronglyMeasurable_const)
    (hs.mono fun _ hw _ ht => (h.sum_right exchangeMark hw ht).sub
      (cumul_cont (backward_variance k.invariant k.stable u T).1).continuousWithinAt) he
  refine ⟨hu',hi',hl'.trans ((lpNorm_add_le hi (ENNReal.one_le_ofReal.mpr hp)).trans
    ((add_le_add hl hc).trans ?_))⟩
  have hw := (sqrt_width N).trans (le_self_pow₀ (width_one N) (by decide : (7:ℕ) ≠ 0))
  have he' := mul_le_mul_of_nonneg_left hw
    (mul_nonneg (by have := k.hd; have := k.hB; positivity : 0 ≤ 4*(B*δ))
      (noiseMaxPrice_pos k.hB hq).le)
  unfold qvCost
  linarith

end Kawasaki.Auxiliary

