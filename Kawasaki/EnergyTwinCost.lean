import Kawasaki.EnergyTwinGrowth

/-! Integrated errors in the two-solution inequality. -/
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

def twinCost (ht : 0 ≤ T) (ν χ D M : ℝ) (W : Fin 3 → Paths H T) (m n : ℕ)
    (X Y Z : Trajectory T) (t : ℝ) :=
  dissipDiff ht ρ ν m n (X-Y) t +
    2*χ*mixedGap ρ m n (unfoldPath ht X t) (unfoldPath ht Y t) +
    twinGap ht D M χ W m n X Y Z t

theorem twinCost_nn (ht : 0 ≤ T) (hn : 0 < ν) (hc : 0 ≤ χ) (D M : ℝ)
    (W : Fin 3 → Paths H T) (hm : 0 < m) (h : 2*m ≤ n) (X Y Z : Trajectory T) (t : ℝ) :
    0 ≤ twinCost ht ν χ D M W m n X Y Z t :=
  add_nonneg (add_nonneg (mul_nonneg hn.le (sub_nonneg.mpr (grad_nested H hm h _)))
    (mul_nonneg (by positivity) (mix_nn _ _ _ _ _))) (twinGap_nn _ _ _ hc _ _ _ _ _ _ _)

theorem EnhancedEquation.twinCost_int (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hy : EnhancedEquation ht M ν A χ q Z W Y) (D : ℝ) (m n : ℕ) :
    Integrable (twinCost ht ν χ D M W m n X Y Z) (timeLaw T) :=
  ((dissip_int ht ρ ν m n (X-Y)).add ((time_int (mixed_cont ht ρ m n X Y) T).const_mul
    (2*χ))).add (hx.twinGap_int hy D m n)

theorem EnhancedEquation.twinCost_limit (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hy : EnhancedEquation ht M ν A χ q Z W Y) (hn : 0 < ν) (hc : 0 < χ)
    (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop)
    (he : Tendsto (fun j => accum (twinGap ht D M χ W (φ j) (ψ j) X Y Z) T)
      atTop (𝓝 0)) :
    Tendsto (fun j => accum (twinCost ht ν χ D M W (φ j) (ψ j) X Y Z) T)
      atTop (𝓝 0) := by
  obtain ⟨_,hx'⟩ := hx.energy.spends H hn hc.le
  obtain ⟨_,hy'⟩ := hy.energy.spends H hn hc.le
  have ha := (hx'.sub hy' hn hc.le).dissip_limit H hn hc.le hφ hψ
  have hb := hx'.mixed_limit hy' H hn hc.le hφ hψ
  have hh := (ha.add hb).add he
  simp only [add_zero] at hh
  refine hh.congr fun j => ?_
  have hu := dissip_int ht ρ ν (φ j) (ψ j) (X-Y)
  have hv := (time_int (mixed_cont ht ρ (φ j) (ψ j) X Y) T).const_mul (2*χ)
  unfold accum twinCost
  erw [integral_add (hu.add hv) (hx.twinGap_int hy D (φ j) (ψ j))]
  simp only [Pi.add_apply]
  rw [integral_add hu hv]

end Kawasaki.Energy

