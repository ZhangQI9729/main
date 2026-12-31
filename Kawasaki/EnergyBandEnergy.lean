import Kawasaki.EnergyDiskSpectrum

/-! Exact Sobolev and quartic energies on a frequency disk. -/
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

theorem InBand.row_eq (hp : InBand n p) (H : Cutoff ρ) (hm : 0 < m) (hl : n ≤ m) (M : ℝ) :
    row ρ m (spectrum M p) = amplitudes p := by
  rw [← row_read H,hp.cutSpec H hm hl M,spectrum_read]

theorem InBand.light_eq (hp : InBand n p) (H : Cutoff ρ) (hm : 0 < m) (hl : n ≤ m) :
    light ρ m p = ‖p‖^2 :=
  (light_le H _ _).antisymm ((hp.mono hl).square.symm.le.trans (sharp_le_light H hm p))

theorem InBand.gradient (hp : InBand n p) (H : Cutoff ρ) (hm : 0 < m) (hl : n ≤ m) :
    gradAt ρ m p = gradFull p := by
  rw [gradAt,hp.row_eq H hm hl,gradFull,tsum_eq_sum (s := cut (2*m))]
  · rfl
  intro i hi
  simp [modeCost,amplitudes,(hp.mono (show n ≤ 2*m by omega)) i hi]

theorem InBand.profile_eq (hp : InBand n p) (H : Cutoff ρ) (hm : 0 < m) (hl : n ≤ m) :
    profile ρ m p = function4 ρ p := by
  refine tendsto_nhds_unique tendsto_const_nhds ((hp.h1.converges H).congr' ?_)
  filter_upwards [eventually_ge_atTop m] with j hj
  have h : low ρ j p = low ρ m p :=
    fourierT_injective ((hp.lowPass H (hm.trans_le hj) (hl.trans hj) 0).trans
      (hp.lowPass H hm hl 0).symm)
  have he : lowReal ρ j p = lowReal ρ m p := by
    ext1 x
    apply Complex.ofReal_injective
    rw [lowReal_eq H,lowReal_eq H,h]
  rw [profile,profile,he]

theorem InBand.fourth (hp : InBand n p) (H : Cutoff ρ) (hm : 0 < m) (hl : n ≤ m) :
    fourthAt ρ m p = ‖function4 ρ p‖^4 := by
  rw [← profile_norm H hm,hp.profile_eq H hm hl]

theorem InBand.no_gap (hp : InBand n p) (H : Cutoff ρ) (hn : 0 < n) :
    fourthGap ρ n (2*n) p = 0 := by
  rw [fourthGap,hp.profile_eq H hn le_rfl,hp.profile_eq H (by omega) (by omega)]
  simp

end Kawasaki.Energy

