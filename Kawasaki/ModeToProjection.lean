import Kawasaki.MomentAggregation

/-! Pass from Gaussian-size increments in individual Fourier modes to the smooth or sharp finite field in order one. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}
variable {E V : Type} [NormedAddCommGroup E] [NormedAddCommGroup V]
  {F : Ω → E} {G : Ω → V} {q j J n : ℕ} {A B C t : ℝ}

def ModeIncrements (P : Measure Ω) (Z : Ω → C(Window T,Spectrum)) :=
  ∀ p : ℕ, 0 < p → ∃ C ≥ (0:ℝ), ∀ n : ℕ, ∀ k ∈ freqBox (4*2^n),
    ∀ s t : Window T, s.val ≤ t.val →
      (∫ w, ‖Z w t k - Z w s k‖^(2*p) ∂P) ≤ C*((2:ℝ)^n)^(2*p)*(t.val-s.val)^p

omit [IsProbabilityMeasure P] in
theorem Marginals.coordinate (hz : Marginals P Z M D) (t : Window T) (k : Frequency) :
    AllLp P (fun w => Z w t k) :=
  fun p hp => (Chaos.free_coordinate M D k p hp).comp_measurePreserving (hz t)

theorem box_cost (hj : J ≤ 2^(n+1)) :
    (2*(1+4*(J:ℝ)) ≤ 18*(2:ℝ)^n) ∧
    ((freqBox (2*J)).card:ℝ) ≤ 81*((2:ℝ)^n)^2 := by
  have h1 : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have h2 : (J:ℝ) ≤ (2:ℝ)^n * 2 := by rw [← pow_succ]; exact_mod_cast hj
  refine ⟨by linarith,?_⟩
  rw [card_freqBox]
  push_cast
  rw [show (81:ℝ) = 9^2 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem projection_cost (hp : 0 < p) (hC : 0 ≤ C) (ht : 0 ≤ t) {x a b : ℝ}
    (hx : 1 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 81*x^2) (hb' : b ≤ 18*x) :
    a^(2*p)*(a*(b^(2*p)*(C*x^(2*p)*t^p))) ≤
      (81^(2*p)*(81*(18^(2*p)*C)))*x^(10*p)*t^p := by
  have hx' := zero_le_one.trans hx
  apply le_trans (b := (81*x^2)^(2*p)*(81*x^2*((18*x)^(2*p)*(C*x^(2*p)*t^p))))
  · gcongr
  calc
    _ = (81^(2*p)*(81*(18^(2*p)*C)))*x^(8*p+2)*t^p := by ring
    _ ≤ _ := by gcongr <;> omega

omit [IsProbabilityMeasure P] in
theorem Marginals.powerAt_lp (hz : Marginals P Z M D) (H : Cutoff ρ) (s : ℝ) (m : ℕ)
    (b : Bool) (J : ℝ) (t : Window T) :
    AllLp P (fun w => Chaos.powerAt H s D m b J (Z w t)) :=
  fun p hp => (Chaos.powerAt_lp (Chaos.free_coordinate M D) H s D m b J p hp).comp_measurePreserving (hz t)

theorem ModeIncrements.projected (hz : Marginals P Z M D) (h : ModeIncrements P Z)
    (H : Cutoff ρ) (hp : 0 < p) :
    ∃ A ≥ (0:ℝ), ∀ n : ℕ, ∀ b (R : ℝ) (J : ℕ), R ≤ (J:ℝ) → J ≤ 2^(n+1) →
      ∀ s t : Window T, s.val ≤ t.val →
        (∫ w, ‖Chaos.powerAt H 1 D 1 b R (Z w t) - Chaos.powerAt H 1 D 1 b R (Z w s)‖^(2*p) ∂P) ≤
          A*((2:ℝ)^n)^(10*p)*(t.val-s.val)^p := by
  obtain ⟨C,hC,hk⟩ := h p hp
  refine ⟨81^(2*p)*(81*(18^(2*p)*C)),by positivity,?_⟩
  intro n b R J hR hJ s t hst
  let c : ℝ := 2*(1+4*J)
  let U k w := c*‖Z w t k - Z w s k‖
  have hu (k) : AllLp P (fun w => ‖Z w t k - Z w s k‖) :=
    all_norm ((hz.coordinate _ _).sub (hz.coordinate _ _))
  have hc : 0 ≤ c := by unfold c; positivity
  have hh (w : Ω) : ‖Chaos.powerAt H 1 D 1 b R (Z w t) - Chaos.powerAt H 1 D 1 b R (Z w s)‖ ≤
      ∑ k ∈ freqBox (2*J), U k w := by
    simp only [U,← mul_sum]
    exact projection_change _ _ _ _ _ hR _ _
  apply (aggregate (u := U) (freqBox (2*J)) (by omega : 0 < 2*p)
    ((hz.powerAt_lp H 1 1 b R t).sub (hz.powerAt_lp H 1 1 b R s))
    (fun k _ => (AllLp.const c).mul (hu k)) (fun _ _ _ => by positivity) (ae_of_all _ hh)).trans
  refine le_trans ?_ (projection_cost hp hC (sub_nonneg.mpr hst)
    (one_le_pow₀ (by norm_num)) (Nat.cast_nonneg _) hc (box_cost hJ).2 (box_cost hJ).1)
  rw [← nsmul_eq_mul,← sum_const]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun k hmem => ?_
  have hm : k ∈ freqBox (4*2^n) :=
    freqBox_mono (show 2*J ≤ 4*2^n by rw [pow_succ] at hJ; omega) hmem
  simp only [U,mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hk n k hm s t hst) (by positivity)

omit [IsProbabilityMeasure P] in
theorem Marginals.pair_power_lp (hz : Marginals P Z M D) (H : Cutoff ρ) (s : ℝ) (m : ℕ)
    (e : Bool) (y : ℕ → ℝ) (b : Bool) (J : ℕ) (t : Window T) :
    AllLp P (fun w => Chaos.radiusPair H s D m e y b J (Z w t)) :=
  fun p hp => (Chaos.radiusPair_lp H s M D m e y b J p hp).comp_measurePreserving (hz t)

theorem ModeIncrements.pair_projected (hz : Marginals P Z M D) (h : ModeIncrements P Z)
    (H : Cutoff ρ) (hp : 0 < p) (e : Bool) {y : ℕ → ℝ} (hy : Chaos.unitRadii y) :
    ∃ A ≥ (0:ℝ), ∀ n : ℕ, ∀ b J, J ≤ 2^(n+1) →
      ∀ s t : Window T, s.val ≤ t.val →
        (∫ w, ‖Chaos.radiusPair H 1 D 1 e y b J (Z w t) -
          Chaos.radiusPair H 1 D 1 e y b J (Z w s)‖^(2*p) ∂P) ≤
          A*((2:ℝ)^n)^(10*p)*(t.val-s.val)^p := by
  obtain ⟨A,hA,hb⟩ := h.projected hz H hp
  refine ⟨A*2^(10*p),by positivity,?_⟩
  intro n b J hJ s t hst
  have hj : J+1 ≤ 2^(n+1+1) := by
    have ht : 0 < 2^(n+1) := by positivity
    rw [pow_succ 2 (n+1)]
    omega
  rw [mul_assoc A,← mul_pow,← pow_succ']
  cases b
  · simpa only [Chaos.radiusPair,Bool.false_eq_true,if_false,Chaos.powerAt_nat]
      using hb (n+1) false J (J+1) (by push_cast; linarith) hj s t hst
  exact hb (n+1) e (y J) (J+1) (by push_cast; exact (hy J).2) hj s t hst

end Kawasaki.Wick

