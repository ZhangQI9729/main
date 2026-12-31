import Kawasaki.HermiteProduct

/-! Equation (errorHermite), strengthened to a maximal bound over all times up to T. -/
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
variable {ρ : Plane → ℝ}
variable (k : Critical K β Q δ m c B D r C)
include h k

def wickJumpError (θ δ : ℝ) (u : Grid N → ℝ) (T : ℝ) (j : ℕ) (t : ℝ) (w : Ω) :=
  Kawasaki.H j (terminalM K β Q θ δ X u T t w) (prediction K Q θ u T t) -
    h.iterFromPast exchangeMark (rowMark Ω K Q θ δ u T) j t w

omit h in
theorem prediction_le (hu : centerVec u ∈ bandBox N) (T t : ℝ) :
    prediction K Q 1 u T t ≤ B*width N := by
  apply le_trans _ (k.toScale.row_variance hu T)
  unfold prediction cumul
  rw [min_self]
  exact setIntegral_mono_set (backward_variance k.invariant k.stable u T).1
    (ae_of_all _ fun _ => mul_nonneg (by norm_num) (energy_nonneg _))
    (Eventually.of_forall (Set.Iic_subset_Iic.mpr (min_le_right _ _)))

theorem errorHermite (H : Cutoff ρ) (hq : 2 ≤ q) (x : Grid N)
    (hu : u = pointRow x ∨ ∃ J : ℝ, 1 ≤ J ∧ u = cutRow ρ J x) (T : ℝ)
    {j : ℕ} (hj : j = 2 ∨ j = 3) :
    let Y := wickJumpError h 1 δ u T j
    (∀ t ≤ T, AEStronglyMeasurable (Y t) μ) ∧
      (∀ᵐ w ∂μ, PastBounded Y T w) ∧ MemLp (pastPeak Y T) (ENNReal.ofReal q) μ ∧
      lpNorm (pastPeak Y T) (ENNReal.ofReal q) μ ≤ hermiteCost H D r B c q * δ * width N^8 := by
  intro Y
  let F := rowMark Ω K Q 1 δ u T
  let M := terminalM K β Q 1 δ X u T
  let U := h.sumFromPast exchangeMark (jumpPower F 3)
  let E := qvError h 1 δ u T
  let Z := correctionCap B δ (width N) (pastPeak M T) (pastPeak E T)
  have ha := terminal_band H x hu
  have hd := k.hd
  have hb := k.hB
  have hw := zero_lt_one.trans_le (width_one N)
  have hf := terminal_hermite h k.toScale u T (by positivity) (k.toScale.row_amplitude Ω ha T)
  have he : ∀ᵐ w ∂μ, ∀ t ≤ T, Y t w =
      if j = 2 then E t w else 3*M t w*E t w - 2*U t w := by
    filter_upwards [hf] with w h' t ht
    obtain ⟨_,h2,h3,_⟩ := h' t ht (prediction K Q 1 u T t)
    rcases hj with rfl|rfl
    · exact h2
    exact h3
  obtain ⟨hs,hm⟩ := row_power_sum h k.toScale u T 2 (.inl rfl)
  obtain ⟨hs',hm'⟩ := row_power_sum h k.toScale u T 3 (.inr rfl)
  have hy (t : ℝ) (ht : t ≤ T) : AEStronglyMeasurable (Y t) μ := by
    have hM := ((terminal_control h k.toScale u T).2 t).integrable.aestronglyMeasurable
    have hE : AEStronglyMeasurable (E t) μ := (hm t ht).sub aestronglyMeasurable_const
    have hY : AEStronglyMeasurable
        (fun w => if j = 2 then E t w else 3*M t w*E t w - 2*U t w) μ := by
      by_cases h2 : j = 2
      · simpa only [if_pos h2] using hE
      simp only [if_neg h2]
      exact ((aestronglyMeasurable_const.mul hM).mul hE).sub
        (aestronglyMeasurable_const.mul (hm' t ht))
    exact hY.congr (he.mono fun _ h' => (h' _ ht).symm)
  have hr : ∀ᵐ w ∂μ, ∀ t < T, ContinuousWithinAt (fun r => Y r w) (Set.Ici t) t := by
    filter_upwards [hs,hs',he] with w h2 h3 hw' t ht
    have hM := (terminal_paths h k.toScale u T w).1 t
    have hE : ContinuousWithinAt (fun s => E s w) (Set.Ici t) t :=
      (h.sum_right exchangeMark h2 ht).sub
        (cumul_cont (backward_variance k.invariant k.stable u T).1).continuousWithinAt
    have hY : ContinuousWithinAt
        (fun r => if j = 2 then E r w else 3*M r w*E r w - 2*U r w) (Set.Ici t) t := by
      by_cases hj' : j = 2
      · simpa only [if_pos hj'] using hE
      simp only [if_neg hj']
      exact ((continuousWithinAt_const.mul hM).mul hE).sub
        (continuousWithinAt_const.mul (h.sum_right exchangeMark h3 ht))
    refine hY.congr_of_eventuallyEq ?_ (hw' t ht.le)
    filter_upwards [Ico_mem_nhdsGE ht] with r hr
    exact hw' r hr.2.le
  have hY : ∀ᵐ w ∂μ, ∀ t ≤ T, |Y t w| ≤ Z w := by
    filter_upwards [hf,he,(terminal_peak h k.toScale ha hq T).1,(Dbound h k H hq x hu T).1]
      with w hw' he' hM hE t ht
    have hz : |U t w| ≤ 4*(B*δ)*(E t w + prediction K Q 1 u T t) := by
      simp only [E,qvError,sub_add_cancel]
      exact (hw' t ht 0).2.2.2
    have hc := correction_cap hb.le hd.le hw.le (hM.le ht) (hE.le ht) (prediction_le k ha T t) hz
    rw [he' t ht]
    split
    · exact hc.1
    exact hc.2
  obtain ⟨hi,hl⟩ := cap_bound h k H hq x hu T
  obtain ⟨hg,hj',hn⟩ := pastPeak_dominate hi hy hr hY
  exact ⟨hy,hg,hj',hn.trans hl⟩

end Kawasaki.Auxiliary

