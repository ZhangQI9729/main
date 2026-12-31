import Kawasaki.EnergyMixedNodes

/-! A vanishing tail estimate for differences on a common grid. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {a d : ℝ} {φ₁ : ℕ → ℕ}

def hTail (J : ℕ) (p : Phase) := √(2 * (gradFull p - ∑ i ∈ cut J, modeCost p i))

theorem H1.hTail_zero (hp : H1 p) : Tendsto (fun J => hTail J p) atTop (𝓝 0) := by
  have hh : Tendsto (fun J => ∑ i ∈ cut J, modeCost p i) atTop (𝓝 (gradFull p)) :=
    (Summable.hasSum hp).comp cut_cofinal
  simpa only [sub_self,mul_zero,sqrt_zero] using ((hh.const_sub (gradFull p)).const_mul 2).sqrt

theorem H1.nodes_gap (hp : H1 p) (H : Cutoff ρ) (hJ : 0 < J) (hm : J ≤ m) (hn : J ≤ n)
    (hm' : 2*m ≤ N) (hn' : 2*n ≤ N) (M : ℝ) :
    one (nodes ρ m N (spectrum M p) - nodes ρ n N (spectrum M p)) ≤ hTail J p := by
  have hh (l : ℕ) (hl : J ≤ l) (hr : 2*l ≤ N) :
      nodes ρ l N (spectrum M p) = (fun _ => M) + waves N N (row ρ l (spectrum 0 p)) := by
    rw [nodes_mass H (hJ.trans_le hl)]
    apply congrArg ((fun _ : Grid N => M) + ·)
    funext j
    exact (low_waves H (hJ.trans_le hl) le_rfl p j).symm.trans
      (low_waves H (hJ.trans_le hl) hr p j)
  rw [hh _ hm hm',hh _ hn hn',add_sub_add_left_eq_sub,← waves_sub,hTail]
  exact le_sqrt_of_sq_le ((one_le_grad le_rfl _).trans
    (mul_le_mul_of_nonneg_left (hp.high H hJ hm hn (by omega)) (by norm_num)))

end Kawasaki.Energy

