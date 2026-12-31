import Kawasaki.EnergyWickTriple

/-! Time integrability of the cubic rough mode and both mixed terms separately. -/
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

def roughMode (ht : 0 ≤ T) (i : RealMode) (U : Paths H T) (s : ℝ) :=
  Comparison.mode i (extend ht U s)

theorem WickTriple.mode_limit (hw : WickTriple D φ Z W) (ht : 0 ≤ T)
    (j : Fin 3) (i : RealMode) :
    TimeLimit T (fun n => roughMode ht i (smoothPowers H D φ Z j n))
      (roughMode ht i (W j)) := by
  let e : C(Rough H,ℝ) := ⟨_,Comparison.mode_cont H i⟩
  have h := ((e.continuous_postcomp (X := Window T)).tendsto (W j)).comp (hw j)
  have hu := (continuous_norm.tendsto (e.comp (W j))).comp h
  obtain ⟨C,hC⟩ := hu.bddAbove_range
  refine TimeLimit.of_bound (fun n => time_int (e.continuous.comp (extend_cont ht _)) T)
    (integrable_const C) ?_ ?_
  · exact Eventually.of_forall fun n => ae_of_all _ fun s =>
      ((e.comp (smoothPowers H D φ Z j n)).norm_coe_le_norm (DPath.point ht s)).trans
        (hC (mem_range_self n))
  exact ae_of_all _ fun s => ((continuous_eval_const (DPath.point ht s)).tendsto _).comp h

theorem WickTriple.mixed_limit (hw : WickTriple D φ Z W) (hx : FiniteEnergy ht ρ χ X)
    (hy : FiniteEnergy ht ρ χ Y) (hφ : Tendsto φ atTop atTop)
    (j : Fin 3) (M L : ℝ) (i : RealMode) :
    TimeLimit T (mixedSequence ht M L i X Y φ (smoothPowers H D φ Z j))
      (mixedPath ht M L i X Y (W j)) :=
  mixed_time hx hy hφ (powers_real _ _ _ _ _) (hw.real j) (hw j) _ _ _

end Kawasaki.Energy

