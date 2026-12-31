import Kawasaki.StableTruncation

/-! Finite-volume high-moment estimate for the unit-window maximum.
Only a one-time moment of the spin field is needed on the right. -/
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
variable {B A d b M ζ ρ a : ℝ} {p : ℕ}
    (h : Chain (K.auxStationary β hQ m hm hp) μ X)
    (k : Scale K β β Q δ m c B)

include h k

theorem max_regular (a : ℝ) :
    Measurable (maxRemainder K β Q δ X a) ∧
    (∀ w, 0 ≤ maxRemainder K β Q δ X a w) ∧
    ∃ C, ∀ w, maxRemainder K β Q δ X a w ≤ C := by
  let Y := remainder K β β Q δ X
  have hy := driven h k.invariant k.stable (k.sector.trans_lt (by norm_num)) δ
  obtain ⟨C,_,hb⟩ := hy.bounded
  have hab : a ≤ a+1 := by linarith
  have hr : RegularOn (fun t w => ‖Y t w‖) a (a+1) :=
    ⟨fun w _ _ => (hy.continuous w).norm.continuousWithinAt,fun w =>
      ⟨C,fun t _ => by rw [abs_of_nonneg (norm_nonneg _)]; exact hb _ _⟩⟩
  exact ⟨hr.measurable hab (fun r _ => ((hy.adapted r).mono (h.past.le _) le_rfl).norm),
    hr.nonneg hab,C,fun _ => peak_le hab fun t _ => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hb _ _⟩

theorem max_lp_all (a : ℝ) : AllLp μ (maxRemainder K β Q δ X a) := by
  obtain ⟨hm,hp,C,hb⟩ := max_regular h k a
  exact (AllLp.const (μ := μ) C).mono hm.aestronglyMeasurable (C := 1) fun w => by
    rw [Real.norm_of_nonneg (hp w),_root_.one_mul,Real.norm_eq_abs]
    exact (hb w).trans (le_abs_self _)

theorem stable_maximum (hA : 0 < A) (hu : 0 < R)
    (ht : remoteTailCost c * mesh N^2 ≤ A) (hd : 6*B*width N*driveCost B*driveScale Q δ ≤ A*R^3)
    (hC : 0 ≤ C) (he : ∑ σ, K.gibbs β m σ * K.fieldRatio δ σ ^ (3*p) ≤ C)
    (hx : R^(3*p)*((1+exitCost N*(1+Fintype.card (Grid N)))*C) ≤ 1)
    (a : ℝ) {q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    lpNorm (maxRemainder K β Q δ X a) (ENNReal.ofReal q) μ ≤ 4*A := by
  have hp : 0 < p := Nat.cast_pos (α := ℝ) |>.mp (hq.trans_le hqp)
  have hl := max_lp_all h k a
  apply lower_lp hl (by positivity) hq hqp
  let Z w := (R * ratioPeak K δ X a w)^(3*p)
  obtain ⟨hi,hb⟩ := ratioPeak_bound h k hC he a
  have hz : Integrable Z μ := by
    simp only [Z,mul_pow]
    exact hi.const_mul _
  have hez : (∫ w, Z w ∂μ) ≤ 1 := by
    simp only [Z,mul_pow,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans hx
  have hi' : Integrable (fun w => ‖maxRemainder K β Q δ X a w‖^p) μ :=
    by simpa only [Real.rpow_natCast] using hl.norm_rpow (Nat.cast_nonneg p)
  have hn := (max_regular h k a).2.1
  apply le_trans (b := ∫ w, (A^p*2^p)*(1+Z w) ∂μ)
  · apply integral_mono_ae hi' (((integrable_const 1).add hz).const_mul _)
    filter_upwards [max_bound h k a] with w hw
    have hp' : 0 ≤ ratioPeak K δ X a w :=
      (h.eval_regular (K.fieldRatio δ) _ _).nonneg
        (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Grid N))]) w
    rw [Real.norm_of_nonneg (hn w)]
    have hh : maxRemainder K β Q δ X a w ≤ A*(1+(R*ratioPeak K δ X a w)^3) := by
      apply hw.trans
      rw [mul_add,mul_one,mul_pow,← mul_assoc A]
      exact add_le_add ht (mul_le_mul_of_nonneg_right hd (by positivity))
    apply (pow_le_pow_left₀ (hn w) hh _).trans
    simp only [Z,Pi.add_apply]
    rw [mul_pow,mul_assoc,pow_mul]
    exact mul_le_mul_of_nonneg_left (power_one_add (by positivity) p) (by positivity)
  rw [integral_const_mul,integral_add (integrable_const _) hz,integral_const,probReal_univ,one_smul]
  have htwo : (2:ℝ) ≤ 2^p := le_self_pow₀ (by norm_num) hp.ne'
  apply (mul_le_mul_of_nonneg_left (show 1+(∫ w, Z w ∂μ) ≤ 2^p by linarith)
    (by positivity : 0 ≤ A^p*2^p)).trans
  exact le_of_eq (by rw [← mul_pow,← mul_pow]; ring)

end Kawasaki.Auxiliary
