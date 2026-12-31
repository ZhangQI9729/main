import Kawasaki.StableGain

/-! Pointwise bound over any unit interval. A full lattice volume of
look-back makes the initial tail at most O(mesh²). -/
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

def maxRemainder (K : Kac (Grid N)) (β Q δ : ℝ) (X : ℝ → Ω → Config (Grid N)) (a : ℝ) :=
  peak (fun t w => ‖remainder K β β Q δ X t w‖) a (a+1)

def remoteTailCost (c : ℝ) := 12*envelope/c^4

theorem remoteTailCost_pos (hc : 0 < c) : 0 < remoteTailCost c := by
  have := envelope_pos; unfold remoteTailCost; positivity

theorem tail_bound (N : ℕ) (hc : 0 < c) :
    let n : ℝ := Fintype.card (Grid N)
    2*n*(exp (-(c*n))*(n*envelope/c)) ≤ remoteTailCost c * mesh N^2 := by
  intro n
  have hn : 0 < n := by unfold n; positivity
  have he : exp (-(c*n)) ≤ 6/(c*n)^3 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by positivity)]
    simpa [Nat.factorial] using pow_div_factorial_le_exp (c*n) (by positivity) 3
  have hh := envelope_pos
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ n*envelope/c)) (by positivity : 0 ≤ 2*n)).trans
  have hi : mesh N^2 = n⁻¹ := by unfold n; rw [mesh_card,inv_inv]
  rw [hi,remoteTailCost]
  exact le_of_eq (by field_simp; ring)

include h k

omit [IsProbabilityMeasure μ] in
theorem past_bound {w : Ω} (hw : ∀ t, mag (X t w) = m) (ht : t ∈ Set.Icc a (a+1))
    (hv : 1 ≤ V) (hr : ∀ r ∈ Set.Icc (a-Fintype.card (Grid N)) (a+1),
      K.fieldRatio δ (X r w) ≤ V) (j : Directions N) :
    let n : ℝ := Fintype.card (Grid N)
    |responses X (decay K Q β) (component K β β Q δ) t w j| ≤
      exp (-(c*n))*(n*envelope/c) +
      |K.symbol (index N j.1.val)| / decay K Q β j * (driveCost B*driveScale Q δ*V^3) := by
  intro n
  have hn : 0 < n := by unfold n; positivity
  have ha : c ≤ decay K Q β j :=
    k.gap (mem_erase.mp j.1.property).2 (mem_erase.mp j.1.property).1
  have hd := k.pos.trans_le ha
  have hu := driveCost_pos k.hB
  have hq := k.driveScale_pos
  have hv' := zero_lt_one.trans_le hv
  have he := envelope_pos
  have hc := k.pos
  have hm := h.time_measurable w (component K β β Q δ j)
  have hf (r) := component_abs K k.temp k.temp k.hd k.unit k.hq (k.spin (hw r)) j
  have hst : a-n ≤ t := by linarith [ht.1]
  have h₁ (r) (hr' : r ∈ Set.Ioc (a-n) t) :=
    component_gain k (hw r) hv (hr r ⟨hr'.1.le,hr'.2.trans ht.2⟩) j
  apply (truncate_response hd hm hf (by positivity) h₁ hst).trans
  rw [mul_div_right_comm (|K.symbol (index N j.1.val)|) _ (decay K Q β j)]
  apply add_le_add _ le_rfl
  exact mul_le_mul (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left ht.1 hd.le]))
    (div_le_div_of_nonneg_left (by positivity) hc ha) (by positivity) (exp_pos _).le

omit [IsProbabilityMeasure μ] in
theorem response_bound {w : Ω} (hw : ∀ t, mag (X t w) = m) (ht : t ∈ Set.Icc a (a+1))
    (hv : 1 ≤ V) (hr : ∀ r ∈ Set.Icc (a-Fintype.card (Grid N)) (a+1),
      K.fieldRatio δ (X r w) ≤ V) :
    ‖remainder K β β Q δ X t w‖ ≤ remoteTailCost c * mesh N^2 +
      (6*B*width N*driveCost B*driveScale Q δ)*V^3 := by
  have hv' := zero_lt_one.trans_le hv
  have he := envelope_pos
  have hc := k.pos
  have hh := remoteTailCost_pos hc
  have hu := driveCost_pos k.hB
  have hq := k.driveScale_pos
  have hb := k.hB
  have hw' := zero_lt_one.trans_le (width_one N)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  rw [remainder,synthesize_apply]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun j _ => ((Real.norm_eq_abs _).trans (abs_mul _ _)).le.trans
    ((mul_le_of_le_one_left (abs_nonneg _) (basis_abs j x)).trans
      (past_bound h k hw ht hv hr j))).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_right (directions_card N) (by positivity)).trans
    (tail_bound N hc)) ((mul_le_mul_of_nonneg_right (gain_sum k) (by positivity)).trans_eq ?_)
  ring

theorem max_bound (a : ℝ) : ∀ᵐ w ∂μ,
    maxRemainder K β Q δ X a w ≤ remoteTailCost c * mesh N^2 +
      (6*B*width N*driveCost B*driveScale Q δ)*ratioPeak K δ X a w^3 := by
  filter_upwards [Kac.stationary_sector (k := K) (β := β) h (fun _ => rfl) hm hp] with w hw
  have hr (r) (hu : r ∈ Set.Icc (a-Fintype.card (Grid N)) (a+1)) :
      K.fieldRatio δ (X r w) ≤ ratioPeak K δ X a w :=
    (le_abs_self _).trans ((h.eval_regular (K.fieldRatio δ) _ _).le_peak hu w)
  have hv := (K.ratio_one k.hd _).trans (hr a ⟨sub_le_self _ (by positivity),by linarith⟩)
  apply peak_le (by linarith)
  intro t ht
  rw [abs_of_nonneg (norm_nonneg _)]
  exact response_bound h k (fun _ => (hw _).1) ht hv hr

end Kawasaki.Auxiliary
