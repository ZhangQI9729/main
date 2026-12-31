import Kawasaki.EnergyTracking

/-! Terminal distance for two decoded paths under delayed feedback. -/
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
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {M D₀ ν A χ : ℝ} {x y z : Phase}
  {G₀ : Chart H M D₀ ν A χ T} {N : Net} {S : Schedule Q σ R l}
variable {k : ℝ → ℝ} {ε : ℝ} {n m j : ℕ}
variable {L δ : ℝ}

namespace Chart
variable (G : Chart H M D₀ ν A χ T)

theorem meeting (hT : 0 < T) (hδ : 0 < δ) (hR : 0 < R)
    (S : ℕ → Schedule Q σ R ⟨T,G.ht,le_rfl⟩) (hg : w ∈ G.good z K)
    (hx : G.validKey x w) (hy : ∀ n, G.validKey y ((S n).apply w))
    (hl : ‖x‖^2 ≤ L) (hl' : ‖y‖^2 ≤ L) (ha : T*R^2 ≤ L)
    (hm : exp (pairCost G.C ν χ K L)*(‖x-y‖/T)^2 < R^2)
    (hf : ∀ n, G.Feedback (S n) x y (gain T δ) (2*mesh n) w) :
    ∀ᶠ n in atTop, ‖G.atReal x w T - G.atReal y ((S n).apply w) T‖ < R*δ := by
  let Y (n : ℕ) := G.atReal x w - G.atReal y ((S n).apply w)
  have hcont : ∀ n, Continuous (Y n) :=
    fun n => (G.atReal_cont _ _).sub (G.atReal_cont _ _)
  have hz := G.anchor hg
  have hdrive (n : ℕ) := G.drive hg.1 (hy n) ((S n).acts w) ((S n).lp w) hl'
    (((S n).action_bound w).trans ha)
  refine tracking (Y := Y) (u := fun n => (S n).control w) hT hδ (exp_pos _) hR hm hcont
    (fun n => (S n).lp w) (fun n => (S n).bound w) hf ?_ ?_
  · intro n m t ht
    have he := hz.prefix_bound (hdrive n) (hdrive m) ht
    rw [G.initial (hy n),G.initial (hy m),sub_self,norm_zero,zero_pow (by decide),zero_add] at he
    simp only [Y,Pi.sub_apply,sub_sub_sub_cancel_left,norm_sub_rev (G.atReal y ((S m).apply w) t)]
    exact he
  · intro n t ht
    have hp : offset (gain T δ) (0-(S n).control w) (G.raw x w) (G.raw y ((S n).apply w)) =
        miss T δ (Y n) ((S n).control w) := by
      ext1 s
      simp only [Y,offset,Pi.sub_apply,Pi.zero_apply,zero_sub,loc_sub,miss,atReal]
    have he := hz.prefix_damped (G.plain hg.1 hx hl) (hdrive n) ht
      (time_int (gain_cont hδ T) T) (fun s => (gain_pos hδ T s).le)
      (hp.symm ▸ miss_lp hδ (hcont n) ((S n).lp w))
    rw [hp,G.initial hx,G.initial (hy n)] at he
    exact he

end Chart

end Kawasaki.Energy

