import Kawasaki.NoiseProcess

/-! An exponential estimate for the spatial supremum on a whole
unit time interval. Both sides refer to the actual two-sided chain. -/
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
    {h : Chain (K.auxStationary β hQ m hm hp) μ X}
variable (h : Chain (K.auxStationary β hQ m hm hp) μ X)
    (hm' : |(m:ℝ)/Fintype.card (Grid N)| ≤ 1/2) (hβ : |β| ≤ 2)
    (hd : 0 < δ) (hq : Q = Fintype.card (Grid N)*δ^2)
    (hk : K.TranslationInvariant) (ha : Stable K Q θ)
    (hl : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)
    (hv : ∑ i ∈ freqBox N, K.auxVariance Q θ i ≤ V) (ht : |θ| ≤ 2) (hd' : δ ≤ 1)

def peakCost (N : ℕ) (V : ℝ) :=
  spatialCost N V + (exitCost N+speed N)*spatialCost N V

def maxNoise (K : Kac (Grid N)) (β θ Q δ : ℝ) (X : ℝ → Ω → Config (Grid N)) (a : ℝ) :=
  peak (magnitude K δ X (remainder K β θ Q δ X)) a (a+1)

include h hm' hβ hd hq hk ha hl hv ht hd' in
theorem noise_peak (a : ℝ) :
    Integrable (fun w => exp (maxNoise K β θ Q δ X a w)) μ ∧
    (∫ w, exp (maxNoise K β θ Q δ X a w) ∂μ) ≤ peakCost N V := by
  let Y := remainder K β θ Q δ X
  let U := magnitude K δ X Y
  have hy : Driven h Y (velocity K β θ Q δ) := driven h hk ha (by linarith) δ
  have hab : a ≤ a+1 := by linarith
  obtain ⟨C,_,hc⟩ := magnitude_bound hy
  have hs : ∀ᵐ w ∂μ, ∀ s, |spinMean (X s w)| ≤ 1/2 := by
    filter_upwards [Kac.stationary_sector (k := K) (β := β) h (fun _ => rfl) hm hp] with w hw s
    rw [spinMean,(hw s).1]; exact hm'
  have hu : Q ≤ Fintype.card (Grid N) := by
    rw [hq]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le hd')
  have hr (s : ℝ) : ∀ᵐ w ∂μ, ∑ b, (K.auxSystem β hQ).rate (X s w) b ≤ exitCost N :=
    hs.mono fun w hw => exit_bound K hβ hQ hu (hw s)
  have hh (s t : ℝ) (hst : s ≤ t) : ∀ᵐ w ∂μ, X s w = X t w → U s w-U t w ≤ speed N*(t-s) :=
    hs.mono fun w hw => noise_change h hβ ht hd hd' hq ha hw hst
  have hreg : RegularOn U a (a+1) := magnitude_regular hy _ _
  have hx := h.exponential_peak (magnitude_adapted hy) hc hreg hr (exitCost_pos N).le
    hh (speed_pos N).le
    (magnitude_laplace hy (remainder_center _ _ _ _ _ _ _) hm' hβ hd hq hk ha hl hv)
    (spatial_pos N V).le hab
  let G (r : ℝ) (w : Ω) := exp (U r w)
  have hG : RegularOn G a (a+1) :=
    ⟨fun w r ht => Real.continuous_exp.continuousAt.comp_continuousWithinAt (hreg.right w r ht),
      fun w => ⟨exp C,fun r _ => by
        rw [show G r w = exp (U r w) from rfl,abs_of_pos (Real.exp_pos _)]
        exact exp_le_exp.mpr (hc r w)⟩⟩
  have he : (fun w => exp (maxNoise K β θ Q δ X a w)) = peak G a (a+1) := by
    funext w
    have h₁ (r : ℝ) (hr : r ∈ Set.Icc a (a+1)) :
        exp (U r w) ≤ peak G a (a+1) w :=
      (le_abs_self _).trans (hG.le_peak hr w)
    have hpos := (Real.exp_pos _).trans_le (h₁ a (Set.left_mem_Icc.mpr hab))
    apply le_antisymm
    · rw [← le_log_iff_exp_le hpos]
      apply peak_le hab
      intro r hr
      rw [abs_of_nonneg (show 0 ≤ U r w from norm_nonneg _),le_log_iff_exp_le hpos]
      exact h₁ r hr
    apply peak_le hab
    intro r hr
    rw [show G r w = exp (U r w) from rfl,abs_of_pos (Real.exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hreg.le_peak hr w))
  rw [he]
  exact ⟨hx.1,hx.2.trans_eq (by rw [add_sub_cancel_left,mul_one]; rfl)⟩

end Kawasaki.Auxiliary
