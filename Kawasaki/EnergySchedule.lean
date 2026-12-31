import Kawasaki.EnergyRectangle

/-! Cumulative control, likelihood and cost through the current grid point. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {l h u : Window T} {Q : Measure (Noise T)} {w v : Noise T}
    {D E : Type} {F : Noise T → D} {G : Noise T → E} {R K : ℝ}
open Comparison
variable {b₁ b₂ : ℝ → Phase} {v₁ v₂ : Noise T}

structure Schedule (Q : Measure (Noise T)) (σ R : ℝ) (l : Window T) where
  U : Noise T → Noise T
  L : Noise T → ℝ≥0∞
  control : Noise T → ℝ → Phase
  mu : Measurable U
  ml : Measurable L
  pos : ∀ w, 0 < L w
  fin : ∀ w, L w < ∞
  pu : Past Q l U
  pl : Past Q l L
  weighted : Weighted Q id (fun w => w + U w) L
  cost : (∫⁻ w, (L w)^2 ∂Q) ≤ ENNReal.ofReal (exp (l.val*R^2/σ))
  bound : ∀ w s, ‖control w s‖ ≤ R
  stop : ∀ w s, l.val < s → control w s = 0
  lp : ∀ w, MemLp (control w) 2 (timeLaw T)
  acts : ∀ w, Adds w (w+U w) (control w)

namespace Schedule
variable (S : Schedule Q σ R l)

def apply (w : Noise T) := w + S.U w

theorem meas : Measurable S.apply := measurable_id.add S.mu

theorem ac : Q.map S.apply ≪ Q := by
  have he := S.weighted.ac measurable_id S.meas S.ml (fun w => (S.pos w).ne')
  rwa [Measure.map_id] at he

theorem action_bound (w : Noise T) : action T (S.control w) ≤ T*R^2 :=
  action_le (l.property.1.trans l.property.2) (S.lp w) (fun _ _ => S.bound _ _)

def empty (Q : Measure (Noise T)) [IsProbabilityMeasure Q] (σ : ℝ) (ht : 0 ≤ T) (hR : 0 ≤ R) :
    Schedule Q σ R ⟨0,le_rfl,ht⟩ where
  U := fun _ => 0
  L := fun _ => 1
  control := fun _ => 0
  mu := measurable_const
  ml := measurable_const
  pos _ := zero_lt_one
  fin _ := ENNReal.one_lt_top
  pu := Past.const _ _ _
  pl := Past.const _ _ _
  weighted := by simpa only [add_zero] using weighted_id Q
  cost := by simp
  bound _ _ := by simpa
  stop _ _ _ := rfl
  lp _ := MemLp.zero
  acts w := by rw [add_zero]; exact Adds.zero w

theorem extend_cost (d : Decision Q l R) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hl : l ≤ h) :
    (∫⁻ w, (S.L w * d.likelihood σ h w)^2 ∂Q) ≤ ENNReal.ofReal (exp (h.val*R^2/σ)) := by
  refine (d.cost hQ hσ hl S.ml S.pl).trans ((mul_le_mul_right S.cost _).trans ?_)
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    show (h.val-l.val)*R^2/σ + l.val*R^2/σ = h.val*R^2/σ by ring]

end Schedule

end Kawasaki.Energy

