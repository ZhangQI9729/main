import Kawasaki.EnergyPulseSplit

/-! Appending observations of a Brownian path under a pulse translation. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
open BrownianTimes
variable {S : Finset (Window T)} {u : Window T}

def perturbed (S : Finset (Window T)) (B : RealMode → ℝ → W → ℝ) (p : Phase) (a b : ℝ)
    (w : W) (i : RealMode) (t : S) := B i t.val w + push p (spanTime a b t.val) i

theorem perturbed_meas (h : DiagonalBracket P 𝓕 T B (fun i => σ*rate i))
    (S : Finset (Window T)) (p : Phase) (a b : ℝ) :
    Measurable[𝓕 (last S)] (perturbed S B p a b) :=
  (BrownianTimes.measurable h S).add measurable_const

theorem previous_perturbed (h : DiagonalBracket P 𝓕 T B (fun i => σ*rate i))
    (S : Finset (Window T)) (p : Phase) (ha : 0 ≤ a) (hab : a ≤ b) (w : W) (i : RealMode) :
    previous S (perturbed S B p a b w i) = B i (last S) w + push p (spanTime a b (last S)) i := by
  by_cases hs : S.Nonempty
  · rw [previous,last,dif_pos hs,dif_pos hs]; rfl
  rw [previous,last,dif_neg hs,dif_neg hs,(h.diag i).left.zero,span_start ha hab,push_zero]
  simp

def grow (S : Finset (Window T)) (u : Window T) (z : (RealMode → S → ℝ) × Channels) :=
  fun i => BrownianTimes.append S u (z.1 i,z.2 i)

theorem grow_meas (S : Finset (Window T)) (u : Window T) : Measurable (grow S u) :=
  measurable_pi_lambda _ fun i => (measurable_append _ _).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem grow_perturbed (h : DiagonalBracket P 𝓕 T B (fun i => σ*rate i))
    (ha : 0 ≤ a) (hab : a ≤ b)
    (he : push p (spanTime a b u.val) =
      push p (spanTime a b (last S)) + push q (u.val-last S)) :
    grow S u ∘ (fun w => (perturbed S B p a b w,jointInc B (last S) u.val w + push q (u.val-last S)))
    = perturbed (insert u S) B p a b := by
  funext w i t
  simp only [Function.comp_apply,grow,BrownianTimes.append]
  split
  · rfl
  rename_i ht
  have hr := (Finset.mem_insert.mp t.property).resolve_right ht
  rw [previous_perturbed h _ _ ha hab]
  simp only [Pi.add_apply,perturbed,hr,jointInc,inc,he]
  ring

end Kawasaki.Energy

