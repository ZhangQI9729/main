import Kawasaki.JumpVariance

/-! One pathwise limit for all terminal times, including signed jump sums dominated by the squares. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t T C : ℝ} {w : Ω}
namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

def sumFromPast (F : Marked Ω I) (t : ℝ) (w : Ω) :=
  limUnder atBot fun a => h.jumping label F a t w

def sumsAt (F : Marked Ω I) (T : ℝ) (w : Ω) :=
  Tendsto (fun a => h.jumping label F a T w) atBot (𝓝 (h.sumFromPast label F T w))

omit [Fintype I] in
theorem jumping_piece (F : Marked Ω I) (hab : a ≤ b) (hbt : b ≤ t) (w : Ω) :
    h.jumping label F a t w = h.jumping label F a b w + h.jumping label F b t w :=
  (h.regular w).jumpSum_add hab hbt _

omit [Fintype I] in
theorem jumping_antitone (hf : ∀ s i, 0 ≤ F s w i) (T : ℝ) :
    Antitone fun a => h.jumping label F a T w := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg ((h.regular w).jumps_subset hab le_rfl)
    (fun _ _ _ => hf _ _)

omit [Fintype I] in
theorem sums_of_bound (hf : ∀ s i, 0 ≤ F s w i)
    (hB : BddAbove (Set.range fun a => h.jumping label F a T w)) : h.sumsAt label F T w := by
  have he := tendsto_atBot_ciSup (h.jumping_antitone label hf T) hB
  rw [sumsAt,sumFromPast,he.limUnder_eq]
  exact he

omit [Fintype I] in
theorem sum_pieces (hf : h.sumsAt label F T w) (ht : t ≤ T) :
    h.sumsAt label F t w ∧
      h.sumFromPast label F T w = h.sumFromPast label F t w + h.jumping label F t T w := by
  have he : Tendsto (fun a => h.jumping label F a t w) atBot
      (𝓝 (h.sumFromPast label F T w - h.jumping label F t T w)) := by
    apply (hf.sub_const (h.jumping label F t T w)).congr'
    filter_upwards [eventually_le_atBot t] with a ha
    simp only [h.jumping_piece label F ha ht,add_sub_cancel_right]
  change _ ∧ _ = (limUnder atBot fun a => h.jumping label F a t w) + _
  exact ⟨by rwa [sumsAt,sumFromPast,he.limUnder_eq],by rw [he.limUnder_eq,sub_add_cancel]⟩

omit [Fintype I] in
theorem sum_vanish (hf : h.sumsAt label F T w) :
    Tendsto (fun t => h.sumFromPast label F t w) atBot (𝓝 0) := by
  have hg := hf.const_sub (h.sumFromPast label F T w)
  rw [sub_self] at hg
  apply hg.congr'
  filter_upwards [eventually_le_atBot T] with t ht
  exact sub_eq_of_eq_add (h.sum_pieces label hf ht).2

omit [Fintype I] in
theorem signed_sums (hB : BddAbove (Set.range fun a => h.jumping label F a T w))
    (hg : ∀ s i, |G s w i| ≤ C * F s w i) (hc : 0 ≤ C) (hf : ∀ s i, 0 ≤ F s w i) :
    h.sumsAt label G T w ∧ |h.sumFromPast label G T w| ≤ C*h.sumFromPast label F T w := by
  have he (a : ℝ) : |h.jumping label G a T w| ≤ C*h.jumping label F a T w := by
    simp only [jumping,StepPath.jumpSum,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hg _ _)
  have hu := h.sums_of_bound label hf hB
  let P : Marked Ω I := fun s v i => G s v i + C * F s v i
  have hp (s i) : 0 ≤ P s w i := neg_le_iff_add_nonneg'.mp (neg_le.mp (abs_le.mp (hg s i)).1)
  have hv (a : ℝ) : h.jumping label P a T w =
      h.jumping label G a T w + C*h.jumping label F a T w := by
    simp only [jumping,P,StepPath.jumpSum,sum_add_distrib,mul_sum]
  have hs : h.sumsAt label P T w := by
    apply h.sums_of_bound label hp
    obtain ⟨L,hL⟩ := hB
    refine ⟨C*L+C*L,?_⟩
    rintro _ ⟨a,rfl⟩
    dsimp only
    rw [hv]
    have ht := mul_le_mul_of_nonneg_left (hL (Set.mem_range_self a)) hc
    exact add_le_add ((le_abs_self _).trans ((he a).trans ht)) ht
  have hz : Tendsto (fun a => h.jumping label G a T w) atBot
      (𝓝 (h.sumFromPast label P T w - C*h.sumFromPast label F T w)) := by
    apply (hs.sub (hu.const_mul C)).congr
    intro a
    dsimp
    rw [hv,add_sub_cancel_right]
  have hl : h.sumsAt label G T w := by rwa [sumsAt,sumFromPast,hz.limUnder_eq]
  exact ⟨hl,le_of_tendsto_of_tendsto' hl.abs (hu.const_mul C) he⟩

end Kawasaki.JumpSystem.Chain

