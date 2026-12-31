import Kawasaki.ForceEnvelope

/-! Explicit polynomial costs for the exponential maximum bound. -/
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

def speed (N : ℕ) := 4*(Fintype.card (Grid N):ℝ)^2*envelope
def exitCost (N : ℕ) := (Fintype.card (Grid N):ℝ)^2/auxFloor

theorem speed_pos (N : ℕ) : 0 < speed N := by
  have := envelope_pos
  unfold speed; positivity

theorem exitCost_pos (N : ℕ) : 0 < exitCost N := div_pos (by positivity) auxFloor_pos

theorem exit_bound (K : Kac (Grid N)) (hβ : |β| ≤ 2) (hQ : 0 ≤ Q)
    (hu : Q ≤ Fintype.card (Grid N)) (hs : |spinMean σ| ≤ 1/2) :
    (∑ b, (K.auxSystem β hQ).rate σ b) ≤ exitCost N := by
  rw [Fintype.sum_prod_type]
  simp only [Kac.auxSystem,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (exit_le hβ hs) hQ).trans
    ((mul_le_mul_of_nonneg_right hu (div_nonneg (by positivity) auxFloor_pos.le)).trans_eq
      (by rw [exitCost,sq,mul_div_assoc]))

omit [IsProbabilityMeasure μ] in
theorem speed_bound (h : Chain (K.auxStationary β hQ m hm hp) μ X)
    (hβ : |β| ≤ 2) (ht : |θ| ≤ 2) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hq : Q = Fintype.card (Grid N)*δ^2) (ha : Stable K Q θ)
    {w : Ω} (hs : ∀ t, |spinMean (X t w)| ≤ 1/2) (hst : s ≤ t) :
    ‖remainder K β θ Q δ X t w - remainder K β θ Q δ X s w‖ ≤ speed N*(t-s) := by
  let D : ℝ := 2*(Fintype.card (Grid N)*envelope)*(t-s)
  have he := envelope_pos
  have hdiff := sub_nonneg.mpr hst
  have hD : 0 ≤ D := by unfold D; positivity
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (speed_pos _).le hdiff)).mpr
  intro x
  simp only [remainder,Pi.sub_apply,synthesize_apply,← sum_sub_distrib,← mul_sub]
  apply (norm_sum_le _ _).trans
  have hr (j : Directions N) : |responses X (decay K Q θ) (component K β θ Q δ) t w j -
      responses X (decay K Q θ) (component K β θ Q δ) s w j| ≤ D :=
    pastExp_diff (ha.positive j) (h.time_measurable w (component K β θ Q δ j))
      (fun r => component_abs K hβ ht hd hd' hq (hs r) j) hst
  apply le_trans (b := ∑ _j : Directions N, D)
  · apply sum_le_sum
    intro j _
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (basis_abs j x)).trans (hr j)
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (directions_card N) hD).trans_eq
  unfold speed D
  ring

omit [IsProbabilityMeasure μ] in
theorem noise_change (h : Chain (K.auxStationary β hQ m hm hp) μ X)
    (hβ : |β| ≤ 2) (ht : |θ| ≤ 2) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hq : Q = Fintype.card (Grid N)*δ^2) (ha : Stable K Q θ)
    {w : Ω} (hs : ∀ t, |spinMean (X t w)| ≤ 1/2) (hst : s ≤ t) (he : X s w = X t w) :
    ‖noise K δ (X s w,remainder K β θ Q δ X s w)‖ -
    ‖noise K δ (X t w,remainder K β θ Q δ X t w)‖ ≤ speed N*(t-s) := by
  apply (norm_sub_norm_le _ _).trans
  rw [he]
  have hu (σ : Config (Grid N)) (x y : Grid N → ℝ) :
      noise K δ (σ,x)-noise K δ (σ,y) = y-x := by
    funext r; simp only [noise,fluct,Pi.sub_apply]; ring
  rw [hu]
  exact speed_bound h hβ ht hd hd' hq ha hs hst

end Kawasaki.Auxiliary
