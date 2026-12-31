import Kawasaki.EnergyPulseArray

/-! Change of law for every finite set of observation times resolving the two endpoints. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
open BrownianTimes
variable {S : Finset (Window T)} {u : Window T}

variable [IsProbabilityMeasure P]

theorem finite_pulse (h : DiagonalBracket P 𝓕 T B (fun i => σ*rate i)) (hσ : 0 < σ)
    (hp : Sparse p) (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : tracks S a) (hr : tracks S b) :
    Weighted P (observations S B) (perturbed S B p a b) (paidUntil σ a b p B (last S)) := by
  induction S using Finset.induction_on_max with
  | h0 =>
    have hz : last (∅ : Finset (Window T)) = 0 := by simp [last]
    have hv : perturbed (∅ : Finset (Window T)) B p a b = observations ∅ B :=
      funext fun _ => funext fun _ => Subsingleton.elim _ _
    have hx (w) : jointInc B (min a 0) (min b 0) w = 0 := by
      funext i; simp [jointInc,inc,min_eq_right ha,min_eq_right (ha.trans hab)]
    intro f _
    simp only [paidUntil,hz,span_start ha hab,hx,weight_none,hv,one_mul]
  | step u S hu ih =>
    have hx := ih (tracks.previous hu hl) (tracks.previous hu hr)
    obtain ⟨hs,hst⟩ := last_le hu
    obtain ⟨q,hq,hg,hL⟩ := pulse_split hp σ B hst hab (tracks.align hu hl) (tracks.align hu hr)
    have hv := hx.append (channel_law h hs hst u.property.2) (BrownianTimes.measurable h S)
      (perturbed_meas h S p a b) (paid_meas h hp ha hab ⟨hs,hst.trans u.property.2⟩)
      (push_meas q _) (weight_meas hq σ _) (step_weighted hσ (sub_nonneg.mpr hst) hq)
    have hh := hv.map (grow_meas S u)
    have hm : grow S u ∘ (fun w => (observations S B w,jointInc B (last S) u.val w)) =
        observations (insert u S) B := append_eq h S u
    rw [hm,grow_perturbed h ha hab hg] at hh
    rw [last_insert hu,show paidUntil σ a b p B u.val = _ from funext hL]
    exact hh

theorem full_pulse (h : DiagonalBracket P 𝓕 T B (fun i => σ*rate i)) (hσ : 0 < σ)
    (hp : Sparse p) {l r : Window T} (hab : l ≤ r) (hl : l ∈ S) (hr : r ∈ S) :
    Weighted P (observations S B) (perturbed S B p l r)
      (fun w => weightStep σ p (r.val-l.val) (jointInc B l r w)) := by
  have he := finite_pulse (S := S) h hσ hp l.property.1 hab
    (Or.inr ⟨l,hl,rfl⟩) (Or.inr ⟨r,hr,rfl⟩)
  have hll : l.val ≤ last S := le_last (S := S) ⟨l,hl⟩
  have hrr : r.val ≤ last S := le_last (S := S) ⟨r,hr⟩
  unfold paidUntil at he
  simpa only [spanTime,min_eq_left hll,min_eq_left hrr] using he

end Kawasaki.Energy

