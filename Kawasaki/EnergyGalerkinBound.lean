import Kawasaki.EnergyBandPath

/-! The critical Galerkin energy inequality with constants independent of the frequency cutoff. -/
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

theorem ProjectedShift.coercive (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (H : Cutoff ρ) (hd : Dual ρ C) (hn : 0 < n) (hν : 0 < ν) (hc : 0 ≤ χ)
    (hu : ∀ j s, ‖sharpPowers H D n Z j s‖ ≤ U) (s : Window T) :
    ‖X s‖^2 + (ν/4*gradTime ht X s + χ/4*fourthTime ht ρ X s) ≤
      upper C ν A χ (sharpCap M U) T (‖X ⟨0,le_rfl,ht⟩‖^2) := by
  have hk := loadRate_nn hν C A χ (sharpCap M U)
  have hl := loadConst_nn hν C A χ (sharpCap M U)
  have hh := (hx.balance H hn).coercive s.property hk (dis_int ht ρ ν χ n (2*n) X)
    (dis_nn ht ρ hν.le hc _ _ _) (integrable_const _) (fun _ => hl) (sq_nonneg _) (by
      refine ae_of_all _ fun t => ?_
      have hb : InBand n (unfoldPath ht X t) := hx.band _
      have hz : NoiseBound ρ (matched ρ D n) M (sharpCap M U) (2*n)
          (unfoldPath ht (diskPath n Z) t) :=
        sharp_noise H hn D M Z _ (fun j => hu j _)
      have he := hd.projectedWork_le H hν hc hn le_rfl hz A (unfoldPath ht X t)
      rw [hb.gradient H (by omega : 0 < 2*n) (by omega),hb.gradient H hn le_rfl,
        sub_self,mul_zero,add_zero,hb.no_gap H hn,mul_zero,add_zero] at he
      unfold dissipation
      rw [hb.gradient H hn le_rfl]
      exact he)
  rw [unfold_eq,unfold_at ht X (left_mem_Icc.mpr ht),band_dis ht H ν χ hn hx.band,
    accum,time_const ht] at hh
  exact hh

theorem ProjectedShift.uniform (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (H : Cutoff ρ) (hd : Dual ρ C) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (hu : ∀ j s, ‖sharpPowers H D n Z j s‖ ≤ U) {S : ℝ} (hS : T ≤ S) :
    ‖X‖^2 + gradTime ht X T + fourthTime ht ρ X T ≤
      energyFactor C ν A χ (sharpCap M U) S * (1 + ‖X ⟨0,le_rfl,ht⟩‖^2) := by
  have he := hx.coercive H hd hn hν hc.le hu
  have hh (s : Window T) : 0 ≤ ν/4*gradTime ht X s + χ/4*fourthTime ht ρ X s :=
    add_nonneg (mul_nonneg (by positivity) (gradTime_nn _ _ _))
      (mul_nonneg (by positivity) (fourthTime_nn _ _ _ _))
  exact upper_conversion ht hν hc (sq_nonneg _)
    (fun s => (le_add_of_nonneg_right (hh s)).trans (he s))
    (gradTime_nn _ _ _) (fourthTime_nn _ _ _ _) ((le_add_of_nonneg_left
      (sq_nonneg _)).trans (he ⟨T,ht,le_rfl⟩)) hS

end Kawasaki.Energy

