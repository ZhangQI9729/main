import Kawasaki.EnergyGalerkinBound

/-! The Galerkin difference inequality, with the same dissipation coefficient as in the continuum. -/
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

theorem ProjectedShift.difference (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (hy : ProjectedShift ht ρ D M ν A χ n q Z Y) (H : Cutoff ρ)
    (hd : Dual ρ C) (hn : 0 < n) (hν : 0 < ν) (hc : 0 ≤ χ)
    (hu : ∀ j s, ‖sharpPowers H D n Z j s‖ ≤ U) :
    DifferenceBound ht ν (differenceFactor C ν A χ (sharpCap M U)) X Y := by
  have hx' := band_energy ht H χ hn hx.band
  have hy' := band_energy ht H χ hn hy.band
  have hg := (Changes.primitive (hx'.sub hy' H hc).2.1).scale ν
  refine ((hx.pair_balance hy H hn).add hg).sub_rate (hx'.growth_int hy' _) ?_
  refine ae_of_all _ fun t => ?_
  have hp : InBand n (unfoldPath ht X t) := hx.band _
  have hq : InBand n (unfoldPath ht Y t) := hy.band _
  have hz : NoiseBound ρ (matched ρ D n) M (sharpCap M U) (2*n)
      (unfoldPath ht (diskPath n Z) t) := sharp_noise H hn D M Z _ (fun j => hu j _)
  have h := hp.sub hq
  have hn' : 0 < 2*n := by omega
  have h' : n ≤ 2*n := by omega
  have hm : gamma ρ (2*n) (unfoldPath ht X t) (unfoldPath ht Y t) =
      4*(gradFull (unfoldPath ht X t)+gradFull (unfoldPath ht Y t)) := by
    rw [gamma,hp.gradient H hn' h',hq.gradient H hn' h']
  have he := hd.work_difference H hν hc hn le_rfl hz hm.le A
  rw [h.gradient H hn' h',h.gradient H hn le_rfl,sub_self,mul_zero,add_zero,
    mixedGap,h.no_gap H hn,sqrt_zero,mul_zero,mul_zero,add_zero] at he
  simp only [unfold_sub,twinGrowth]
  exact he.trans (mul_le_mul_of_nonneg_right (noiseRate_bound hν _ _ _ _
    (add_nonneg (tsum_nonneg (modeCost_nn _)) (tsum_nonneg (modeCost_nn _)))) (sq_nonneg _))

theorem ProjectedShift.lipschitz (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (hy : ProjectedShift ht ρ D M ν A χ n q Z Y) (H : Cutoff ρ)
    (hd : Dual ρ C) (hn : 0 < n) (hν : 0 < ν) (hc : 0 ≤ χ)
    (hu : ∀ j s, ‖sharpPowers H D n Z j s‖ ≤ U) (s : Window T) :
    ‖X s-Y s‖^2 + ν*gradTime ht (X-Y) s ≤
      exp (differenceFactor C ν A χ (sharpCap M U)*(s.val+(gradTime ht X s+gradTime ht Y s))) *
      ‖diskPhase n p - diskPhase n q‖^2 := by
  have he := (hx.difference hy H hd hn hν hc hu).comparison (differenceFactor_pos hν _ _ _ _).le
    hν.le (band_energy ht H χ hn hx.band) (band_energy ht H χ hn hy.band) s.property
  rw [unfold_eq,unfold_at ht (X-Y) (left_mem_Icc.mpr ht),ContinuousMap.sub_apply,
    ContinuousMap.sub_apply,hx.start,hy.start,sub_sub_sub_cancel_right] at he
  exact he

end Kawasaki.Energy

