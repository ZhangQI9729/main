import Kawasaki.EnergyPairCost

/-! Convergence of the full error along a cofinal choice of cutoffs. -/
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

theorem pair_accum (ht : 0 ≤ T) (C M D ν A χ : ℝ) (φ : ℕ → ℕ) (m n : ℕ)
    (hp : Continuous P) (X Y Z : Trajectory T) :
    accum (pairError ht C M D ν A χ φ m n P X Y Z) T =
      accum (pairRate ht C ν A χ D n P (X-Z) (Y-Z)) T * massTail (X-Y) m +
      accum (dissipDiff ht ρ ν m n (X-Y)) T +
      (∫ t, 2*χ*mixedGap ρ m n (unfoldPath ht (X-Z) t)
        (unfoldPath ht (Y-Z) t) ∂timeLaw T) +
      accum (workGap ht ρ D M χ φ m n X Y) T := by
  have hu := (pairRate_int ht C ν A χ D n hp (X-Z) (Y-Z)).mul_const (massTail (X-Y) m)
  have hv := dissip_int ht ρ ν m n (X-Y)
  have hw := (time_int (mixed_cont ht ρ m n (X-Z) (Y-Z)) T).const_mul (2*χ)
  unfold accum pairError
  erw [integral_add ((hu.add hv).add hw) (workGap_int ht ρ D M χ φ m n X Y)]
  simp only [Pi.add_apply]
  erw [integral_add (hu.add hv) hw]
  simp only [Pi.add_apply]
  rw [integral_add hu hv,integral_mul_const]

theorem Spends.error_limit (hx : Spends ht ρ ν χ (X-Z) B) (hy : Spends ht ρ ν χ (Y-Z) B')
    (hn : 0 < ν) (hc : 0 ≤ χ) (hp : Continuous P)
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hk : ∀ j, accum (pairRate ht C ν A χ D (b j) P (X-Z) (Y-Z)) T ≤ K)
    (hw : Tendsto (fun j => accum (workGap ht ρ D M χ φ (a j) (b j) X Y) T)
      atTop (𝓝 0)) :
    Tendsto (fun j => accum (pairError ht C M D ν A χ φ (a j) (b j) P X Y Z) T)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun j => accum (pairRate ht C ν A χ D (b j) P (X-Z) (Y-Z)) T *
      massTail (X-Y) (a j)) atTop (𝓝 0) := by
    have he := ((massTail_limit (X-Y)).comp ha).const_mul K
    rw [mul_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => mul_nonneg (accum_nonneg (rate_pos_pair _ _ _ _ _ hn _ _ _ _) _)
        (norm_nonneg _)) fun j => mul_le_mul_of_nonneg_right (hk j) (norm_nonneg _)
  have hv := (hx.diff hy hn hc).dissip_limit H hn hc ha hb
  have hm := hx.mixed_limit hy H hn hc ha hb
  simpa only [add_zero,← pair_accum ht C M D ν A χ φ _ _ hp] using
    (((hl.add hv).add hm).add hw)

end Kawasaki.Energy

