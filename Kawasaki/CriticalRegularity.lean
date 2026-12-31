import Kawasaki.StationaryBand

/-! l:criticalreg. Probability moments of the H^{3/2} norm at each
grid are bounded by a common constant along the sequence. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
open Refresh (hat hat_zero hat_add hat_scale hat_inv hat_sq hat_apply)
open scoped ComplexConjugate
variable {L U : ℝ}

theorem Steady.band_upper (h : Steady K β 1 Q δ m P) (a : Scale K β 1 Q δ m c B)
    (hl : Smoothing K Q L) (hL : 0 < L) (H : Cutoff ρ) (hj : j ∈ gridLevels N)
    (hs : s ≤ 1/4) (hp : 0 < p)
    (he : Upper P (fun w => |gridHSq (-s) (cx (force K β 1 Q δ w.1))|^p) U) :
    Upper P (fun w => (dyadicWeight (7/2) j * gridL2Sq (gridBlock ρ j (cx w.2)))^p)
      ((2*regularPrice c L B s)^p*U) := by
  have hr := bandRate_pos a.hQ a.pos j
  have hh := regularPrice_pos a.pos hL a.hB s
  have ha := (he.scale (by positivity : 0 ≤ (2*regularPrice c L B s)^p)).scale (half_pos hr).le
  have hu := h.int (bandTest_cont K β Q δ ρ p j)
  have ht : ∀ᵐ w ∂P, bandTest K β Q δ ρ p j w +
      (bandRate Q c j/2)*(weightedBand ρ j w.2)^p ≤
      bandRate Q c j/2 * ((2*regularPrice c L B s)^p *
        |gridHSq (-s) (cx (force K β 1 Q δ w.1))|^p) := by
    filter_upwards [h.center] with w hw
    rw [abs_of_nonneg (gridHSq_nonneg _ _),← mul_pow,mul_assoc (2:ℝ)]
    exact band_absorb hp hr (weighted_nonneg _ _ _)
      (mul_nonneg hh.le (gridHSq_nonneg _ _)) (a.weighted hl hL H hj hs hw)
  have hv := work_upper hu (h.band_test hp ρ j) (half_pos hr) ht ha
  rw [← mul_assoc,inv_mul_cancel₀ (half_pos hr).ne',one_mul] at hv
  simpa only [weightedBand,bandSq_eq] using hv

namespace Ensemble
variable (S : Ensemble)

theorem response_blocks (H : Cutoff ρ) (hp : 0 < p) :
    S.BandOrder ρ (7/2) p S.Y := by
  obtain ⟨s,_,hs,U,hU,hu⟩ := S.forcing_bound H hp
  have ht := regularPrice_pos S.hc S.hL S.pos s
  refine ⟨(2*regularPrice S.c S.L S.B s)^p*U,by positivity,?_⟩
  filter_upwards [S.scales,S.laws,S.smooth,hu] with n a h hl he
  exact fun _ hj => h.band_upper a.toScale hl S.hL H hj hs hp he

theorem regular (H : Cutoff ρ) : S.Regular :=
  fun _ hp => (S.response_blocks H hp).sob H hp (by norm_num)

theorem criticalreg (H : Cutoff ρ) {r : ℝ} (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, (∫ w, (√(gridHSq (3/2) (cx (S.Y n w))))^r ∂S.P n) ≤ A := by
  have hp := zero_lt_one.trans_le hr
  let p := ⌈r⌉₊
  have hj : 0 < p := Nat.ceil_pos.mpr hp
  obtain ⟨U,hU,hu⟩ := S.regular H p hj
  refine ⟨1+U,by positivity,?_⟩
  filter_upwards [S.laws,hu] with n h he
  let F := fun w : State (S.size n) => gridHSq (3/2) (cx (S.Y n w))
  have hc : Continuous F := by
    unfold F Y
    simp only [sob_hat]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul
      (((hat_smooth _ i).continuous.comp continuous_snd).norm.pow 2)
  have hi := h.int (hc.sqrt.rpow_const fun _ => Or.inr hp.le)
  apply Upper.integral _ hi
  apply ((Upper.const 1).add he).mono _ le_rfl
  refine ae_of_all _ fun w => ?_
  have hx : 0 ≤ F w := gridHSq_nonneg _ _
  change (√(F w))^r ≤ 1 + |F w|^p
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx,abs_of_nonneg hx]
  rcases le_total (F w) 1 with ht|ht
  · exact (rpow_le_one hx ht (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le zero_le_one
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le ht (by unfold p; linarith [Nat.le_ceil r])

end Ensemble
end Kawasaki.Auxiliary
