import Kawasaki.EnergyGalerkinDifference

/-! Uniform stopped estimates directly for the sharp Galerkin approximations after centering. -/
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
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

theorem Galerkin.shift (h : Galerkin ht ρ D M ν A χ n p w X)
    (hz : LinearReference ht H M ν w Z) (hn : 0 < n) :
    ProjectedShift ht ρ D M ν A χ n p Z (X-diskPath n Z) :=
  (hz.galerkin_iff hn D A χ p _).mp (by rwa [sub_add_cancel])

theorem galerkin_estimates (H : Cutoff ρ) (ht : 0 ≤ T) (hν : 0 < ν) (hc : 0 < χ)
    (M A U : ℝ) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ {n : ℕ} {D : ℝ} {p q : Phase} {w : Noise T}
      {X Y Z : Trajectory T}, 0 < n → LinearReference ht H M ν w Z →
      Galerkin ht ρ D M ν A χ n p w X → Galerkin ht ρ D M ν A χ n q w Y →
      ∀ t : Window T, (∀ j s, s ≤ t → ‖sharpPowers H D n Z j s‖ ≤ U) →
        let x := X - diskPath n Z
        let y := Y - diskPath n Z
        ‖shorten t.property.2 x‖^2 + gradTime ht x t + fourthTime ht ρ x t ≤
          K*(1+‖x ⟨0,le_rfl,ht⟩‖^2) ∧
        DifferenceBound t.property.1 ν L (shorten t.property.2 x) (shorten t.property.2 y) := by
  obtain ⟨C,hd⟩ := dual_exists H
  refine ⟨energyFactor C ν A χ (sharpCap M U) T,differenceFactor C ν A χ (sharpCap M U),
    energyFactor_pos ht hν hc _ _ _,differenceFactor_pos hν _ _ _ _,?_⟩
  intro n D p q w X Y Z hn hz hx hy t hu
  have h := t.property
  have hx' := (hx.shift hz hn).shorten_to h.1 h.2
  have hy' := (hy.shift hz hn).shorten_to h.1 h.2
  have hh (j) (s : Window t) : ‖sharpPowers H D n (shorten h.2 Z) j s‖ ≤ U :=
    hu j (includeTime h.2 s) s.property.2
  have he := hx'.uniform H hd hn hν hc hh h.2
  rw [shorten_gradient ht h.1 h.2,shorten_fourth ht h.1 h.2] at he
  exact ⟨he,hx'.difference hy' H hd hn hν hc.le hh⟩

theorem ProjectedShift.unique (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (hy : ProjectedShift ht ρ D M ν A χ n p Z Y) (H : Cutoff ρ)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 ≤ χ) : X = Y := by
  obtain ⟨C,hd⟩ := dual_exists H
  have hu (j s) := ((sharpPowers H D n Z j).norm_coe_le_norm s).trans
    (norm_le_pi_norm (sharpPowers H D n Z) j)
  refine ContinuousMap.ext fun s => sub_eq_zero.mp (norm_eq_zero.mp ?_)
  have he := hx.lipschitz hy H hd hn hν hc hu s
  rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at he
  nlinarith [mul_nonneg hν.le (gradTime_nn ht (X-Y) s)]

end Kawasaki.Energy

