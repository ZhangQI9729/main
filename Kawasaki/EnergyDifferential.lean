import Kawasaki.EnergyPairCostLimit

/-! Weak differential inequality in the actual low distance. -/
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

theorem pair_drift (ht : 0 ≤ T) (hd : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hm : 0 < m) (h : 2*m ≤ n) (hp : Ready M D χ T φ P Q)
    (he : ∀ s, unfoldPath ht Z s = loc (P s)) (A : ℝ) (X Y : Trajectory T) :
    ∀ᵐ t ∂timeLaw T, linearWork ρ ν A m (unfoldPath ht (X-Y) t) + cubeWork ht ρ D M χ φ m X Y t ≤
      pairRate ht C ν A χ D n P (X-Z) (Y-Z) t * light ρ m (unfoldPath ht (X-Y) t) +
        pairError ht C M D ν A χ φ m n P X Y Z t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  have ha := mul_le_mul_of_nonneg_left (mass_bound H ht (X-Y) hm t)
    (rate_pos_pair ht C A χ D hn n P (X-Z) (Y-Z) t)
  have hb := totalWork_le hd hn hc hm h (hp.mass t (Ioc_subset_Icc_self ht')) A D
    (unfoldPath ht X t) (unfoldPath ht Y t)
  have hu := replace_work ht ρ D M hc φ m n X Y t
  simp only [pairError,pairRate,amp,gammaPath,dissipDiff,unfold_sub,he] at ha ⊢
  linarith only [ha,hb,hu]

theorem Solves.low_bound (hx : Solves ht ρ M D ν A χ φ p w X)
    (hy : Solves ht ρ M D ν A χ φ p w Y) (hd : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hm : 0 < m) (h : 2*m ≤ n) (hp : Ready M D χ T φ P Q)
    (he : ∀ s, unfoldPath ht Z s = loc (P s))
    (hk : accum (pairRate ht C ν A χ D n P (X-Z) (Y-Z)) T ≤ K) (hs : s ∈ Icc 0 T) :
    light ρ m (unfoldPath ht (X-Y) s) ≤
      exp K * accum (pairError ht C M D ν A χ φ m n P X Y Z) T := by
  have hg := pairRate_int ht C ν A χ D n hp.cont (X-Z) (Y-Z)
  have hg' := rate_pos_pair ht C A χ D hn n P (X-Z) (Y-Z)
  have hu := pairError_int ht C M D ν A χ φ m n hp.cont X Y Z
  have hu' := pairError_nn ht C M D A hn hc φ hm h P X Y Z
  have hb := ((hx.light_balance hy m).restrict hs.2).gronwall hs.1
    (hg.mono_measure (time_le hs.2)) hg' (hu.mono_measure (time_le hs.2)) hu'
    ((pair_drift ht hd hn hc hm h hp he A X Y).filter_mono (ae_mono (time_le hs.2)))
  rw [hx.zero_light hy,zero_add] at hb
  exact hb.trans (mul_le_mul (exp_le_exp.mpr ((accum_le hg hg' hs.2).trans hk))
    (accum_le hu hu' hs.2) (accum_nonneg hu' _) (exp_pos _).le)

end Kawasaki.Energy

