import Kawasaki.PastPeak

/-! Linear and squared martingales from the infinite past and their actual maximal moments. -/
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
variable (k : Scale K β θ Q δ m c B)
include h k

theorem power_peak (hu : centerVec u ∈ bandBox N) (hq : 2 ≤ q)
    (T : ℝ) (j : ℕ) {M : ℝ → Ω → ℝ}
    (hz : ∀ᵐ w ∂μ, Tendsto (fun t => M t w) atBot (𝓝 0))
    (hi : ∀ᵐ w ∂μ, ∀ a ≤ T, ∀ t ∈ Set.Icc a T,
      h.compensated exchangeMark (jumpPower (rowMark Ω K Q θ δ u T) (j+1)) a t w =
        M t w - M a w) :
    (∀ᵐ w ∂μ, PastBounded M T w) ∧ MemLp (pastPeak M T) (ENNReal.ofReal q) μ ∧
      lpNorm (pastPeak M T) (ENNReal.ofReal q) μ ≤
        (4*(B*δ))^j * (noiseMaxPrice B q * √(width N)) := by
  let F := jumpPower (rowMark Ω K Q θ δ u T) (j+1)
  let U := h.compensated exchangeMark F
  have hm (a : ℝ) : PredictableMark h.past a F := fun i =>
    (row_pred k.invariant h.past Q θ δ u T a i).comp (continuous_id.pow (j+1)).measurable
  have he : MarkBound F ((4*(B*δ))^(j+1)) := by
    intro t w i
    rw [show F t w i = (rowMark Ω K Q θ δ u T t w i)^(j+1) by rfl,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (k.row_amplitude Ω hu T _ _ _) _
  have hr (a : ℝ) (_ : a ≤ T) : RegularOn (U a) a T :=
    h.comp_regular exchangeMark (by have := k.hB; have := k.hd; positivity) he (hm a) T
  have hp : ∀ᵐ w ∂μ, PastBounded M T w ∧
      Tendsto (fun a => peak (U a) a T w) atBot (𝓝 (pastPeak M T w)) := by
    filter_upwards [hz,hi] with w hw hw'
    have hl := hw.abs
    rw [abs_zero] at hl
    apply peak_to_past hr hw hl
    intro a ha t ht
    rw [show U a t w = _ from hw' a ha t ht,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact ⟨hp.mono fun _ h => h.1,past_lp_limit (T := T)
    (f := fun a => peak (U a) a T) (fun _ ha => row_maximal h k hq hu ha j)
    (hp.mono fun _ h => h.2)⟩

theorem terminal_splits (u : Grid N → ℝ) (T : ℝ) :
    let M := terminalM K β Q θ δ X u T
    ∀ᵐ w ∂μ, ∀ a ≤ T, ∀ t ∈ Set.Icc a T,
      h.compensated exchangeMark (rowMark Ω K Q θ δ u T) a t w = M t w - M a w := by
  intro M
  have ha : ∀ᵐ w ∂μ, ∀ n : ℕ, h.Admissible (-(n:ℝ)) w :=
    ae_all_iff.mpr fun _ => h.allowed (K.aux_runs _ _ _ _ _ _)
  filter_upwards [terminal_increments h k u T,ha] with w hw hw' a _ t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (-a)
  have hs : h.Admissible a w := fun s hs => hw' n s (by linarith)
  exact ((hw _ _ ht.1 ht.2).trans (Kac.spinIntegral_eq h _ _ _ hs)).symm

theorem terminal_peak (hu : centerVec u ∈ bandBox N) (hq : 2 ≤ q) (T : ℝ) :
    let M := terminalM K β Q θ δ X u T
    (∀ᵐ w ∂μ, PastBounded M T w) ∧ MemLp (pastPeak M T) (ENNReal.ofReal q) μ ∧
      lpNorm (pastPeak M T) (ENNReal.ofReal q) μ ≤ noiseMaxPrice B q * √(width N) := by
  intro M
  simpa only [pow_zero,_root_.one_mul] using power_peak h k hu hq T 0 (M := M)
    (ae_of_all _ (terminal_zero h k u T)) (by
      simpa only [zero_add,show ∀ F : Marked Ω (Grid N × Grid N), jumpPower F 1 = F from
        fun F => by ext; simp [jumpPower]] using terminal_splits h k u T)

def squareM (θ δ : ℝ) (u : Grid N → ℝ) (T t : ℝ) (w : Ω) :=
  h.sumFromPast exchangeMark (jumpPower (rowMark Ω K Q θ δ u T) 2) t w -
    terminalBracket K β Q θ δ X u T w t

theorem square_peak (hu : centerVec u ∈ bandBox N) (hq : 2 ≤ q) (T : ℝ) :
    let M := squareM h θ δ u T
    (∀ᵐ w ∂μ, PastBounded M T w) ∧ MemLp (pastPeak M T) (ENNReal.ofReal q) μ ∧
      lpNorm (pastPeak M T) (ENNReal.ofReal q) μ ≤
        4*(B*δ) * (noiseMaxPrice B q * √(width N)) := by
  intro M
  let F := jumpPower (rowMark Ω K Q θ δ u T) 2
  have hs : ∀ᵐ w ∂μ, h.sumsAt exchangeMark F T w := (row_squares h k u T).mono fun _ hb =>
    h.sums_of_bound exchangeMark (fun _ _ => sq_nonneg _) hb
  rw [← pow_one (4*(B*δ))]
  apply power_peak h k hu hq T 1
  · filter_upwards [hs] with w hw
    have hv := (h.sum_vanish exchangeMark hw).sub (cumul_zero (bracket_integrable h k u T w))
    rw [sub_zero] at hv
    exact hv
  filter_upwards [hs] with w hw a _ t ht
  have he := (h.sum_pieces exchangeMark (h.sum_pieces exchangeMark hw ht.2).1 ht.1).2
  change h.jumping exchangeMark F a t w -
    (K.auxSystem β hQ).compensating X exchangeMark
      (fun s z i => spinMark (terminalMark Ω K Q θ δ u T) s z i ^ 2) a t w =
    (h.sumFromPast exchangeMark F t w - terminalBracket K β Q θ δ X u T w t) -
    (h.sumFromPast exchangeMark F a w - terminalBracket K β Q θ δ X u T w a)
  rw [← bracket_increment h k u ht.1 ht.2,he]
  ring

end Kawasaki.Auxiliary

