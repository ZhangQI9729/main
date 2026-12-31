import Kawasaki.EnergyFourTerms

/-! Identification of the renormalized drift for every finite-energy perturbation. -/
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
variable {W : Fin 3 → Paths H T} {j : Fin 3}

theorem WickTriple.drift_limit (hw : WickTriple D φ Z W) (hx : FiniteEnergy ht ρ χ X)
    (hc : 0 < χ) (hφ : Tendsto φ atTop atTop) (M : ℝ) (i : RealMode) :
    TimeLimit T (fun n => cubicPath ht ρ D M (φ n) i (X+Z)) (shiftedDrift ht M W i X) := by
  have hz := hx.sub hx H hc.le
  rw [sub_self] at hz
  have ha := hx.ordinary H hc hφ M i
  have hb := hw.mixed_limit hx hx hφ 0 M M i
  have hd := hw.mixed_limit hx hz hφ 1 M 1 i
  have he := hw.mode_limit ht 2 i
  refine (((ha.add (hb.scale 3)).add (hd.scale 3)).add he).congr ?_
    (fun _ => time_int (cubicPath_cont _ _ _ _ _ _ _) _)
  filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with n hn
  exact funext fun s => (cubicPath_four ht H D M φ i X Z hn s).symm

theorem WickTriple.renormalized (hw : WickTriple D φ Z W) (hx : FiniteEnergy ht ρ χ X)
    (hc : 0 < χ) (hφ : Tendsto φ atTop atTop) (M : ℝ) (i : RealMode) :
    renormalized ht ρ D M χ φ i (X+Z) =
    (hw.drift_limit hx hc hφ M i).target.toL1 _ := by
  rw [Energy.renormalized,if_neg hc.ne']
  exact (hw.drift_limit hx hc hφ M i).conv.limUnder_eq

end Kawasaki.Energy

