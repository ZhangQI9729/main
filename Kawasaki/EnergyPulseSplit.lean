import Kawasaki.EnergyRamp

/-! Splitting the temporal shift and its likelihood at a mesh point. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
open BrownianTimes
variable {S : Finset (Window T)} {u : Window T}

theorem weight_empty (σ t : ℝ) (x : Channels) : weightStep σ 0 t x = 1 := by
  simp [weightStep,densityStep,score]

theorem push_empty (t : ℝ) : push 0 t = 0 := by funext i; simp [push]

omit mW in
theorem pulse_split (hp : Sparse p) (σ : ℝ) (B : RealMode → ℝ → W → ℝ)
    (hst : s ≤ t) (hab : a ≤ b) (ha : t ≤ a ∨ a ≤ s) (hb : t ≤ b ∨ b ≤ s) :
    ∃ q : Phase, Sparse q ∧
      push p (spanTime a b t) = push p (spanTime a b s) + push q (t-s) ∧
      ∀ w, paidUntil σ a b p B t w =
        paidUntil σ a b p B s w * weightStep σ q (t-s) (jointInc B s t w) := by
  have hh (h : t ≤ a ∨ b ≤ s) :
      min a t = min a s ∧ min b t = min b s ∨
      spanTime a b t = 0 ∧ spanTime a b s = 0 ∧
        (∀ w, jointInc B (min a t) (min b t) w = 0) ∧
        ∀ w, jointInc B (min a s) (min b s) w = 0 := by
    rcases h with h|h
    · right
      simp only [spanTime,min_eq_right h,min_eq_right (h.trans hab),min_eq_right (hst.trans h),
        min_eq_right (hst.trans (h.trans hab)),sub_self,true_and]
      constructor <;> intro w <;> funext i <;> simp [jointInc,inc]
    left
    simp [min_eq_left h,min_eq_left (h.trans hst),min_eq_left (hab.trans h),
      min_eq_left ((hab.trans h).trans hst)]
  by_cases hc : t ≤ a ∨ b ≤ s
  · refine ⟨0,sparse_zero,?_⟩
    rcases hh hc with ⟨hl,hr⟩|⟨ht,hs,hv,hw⟩
    · simp [paidUntil,spanTime,hl,hr,push_empty,weight_empty]
    simp [paidUntil,ht,hs,hv,hw,push_empty,weight_empty]
  have h₁ : a ≤ s := ha.resolve_left (fun h => hc (Or.inl h))
  have h₂ : t ≤ b := hb.resolve_right (fun h => hc (Or.inr h))
  have he : spanTime a b t = spanTime a b s + (t-s) := by
    rw [spanTime,spanTime,min_eq_left h₁,min_eq_left (h₁.trans hst),
      min_eq_right h₂,min_eq_right (hst.trans h₂)]
    ring
  refine ⟨p,hp,by rw [he,push_add],fun w => ?_⟩
  have hv : jointInc B (min a t) (min b t) w =
      jointInc B (min a s) (min b s) w + jointInc B s t w := by
    funext i
    simp only [jointInc,inc,Pi.add_apply,min_eq_left h₁,min_eq_left (h₁.trans hst),
      min_eq_right h₂,min_eq_right (hst.trans h₂)]
    ring
  rw [paidUntil,paidUntil,he,hv,weight_add hp]

end Kawasaki.Energy

