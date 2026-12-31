import Kawasaki.HighComparison

/-! A uniform dyadic comparison with a prescribed power of decay for the continuum Wick cutoffs. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p r j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

variable {y : ℕ → ℝ}

theorem radiusPair_lp (H : Cutoff ρ) (s M D : ℝ) (m : ℕ) (b : Bool) (y : ℕ → ℝ)
    (c : Bool) (i : ℕ) :
    AllLp (Wick.reference M D) (radiusPair H s D m b y c i) := by
  cases c
  · exact power_lp H M s D m false i
  · exact powerAt_lp (free_coordinate M D) H s D m b (y i)

theorem radiusPair_cont (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (y : ℕ → ℝ)
    (c : Bool) (i : ℕ) : Continuous (radiusPair H s D m b y c i) := by
  cases c
  · exact power_cont H s D m false i
  · exact powerAt_cont H s D m b (y i)

theorem high_window (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) (b : Bool) (hy : unitRadii y)
    (hp : 0 < p) (hr : r ≤ p) (hs : 2*r+2 < s*(2*p:ℕ)) (hm : m ≤ 4) :
    ∃ C ≥ (0:ℝ), ∀ (n : ℕ) c i, 2^n ≤ i → i ≤ 2^(n+1) →
    (∫ z, ‖radiusPair H (-s) D m b y c i z -
      radiusPair H (-s) D m b y false (2^n) z‖^(2*p) ∂Wick.reference M D) ≤
      C * ((n:ℝ)+1)^(2*(2*p)) / ((2:ℝ)^n)^(2*r) := by
  obtain ⟨l,_,hl⟩ := H.sampling
  have hv : 0 < scale D := by unfold scale; positivity
  let C := besovGain s p r l * pointGain M m p r (2*ceilingCost (scale D)) (scale D)
  refine ⟨C,mul_nonneg (besovGain_pos hs l).le (pointGain_nonneg _ _ _ _ _ hv.le),?_⟩
  intro n c i hi hj
  have step (R : ℝ) (flag : Bool) (ha : ((2^n:ℕ):ℝ) ≤ R) (hb : R ≤ (i:ℝ)+1) :
      (∫ z, ‖powerAt H (-s) D m flag R z -
        power H (-s) D m false (2^n) z‖^(2*p) ∂Wick.reference M D) ≤
        C * ((n:ℝ)+1)^(2*(2*p)) / ((2:ℝ)^n)^(2*r) := by
    have ht : 4*⌈2*R⌉₊ ≤ sizeAt (n+1) := by
      have hu : ⌈2*R⌉₊ ≤ 2*(i+1) := Nat.ceil_le.mpr (by push_cast; linarith)
      have hx : 0 < (2:ℕ)^(n+1) := by positivity
      unfold sizeAt
      omega
    have ht' := (Nat.mul_le_mul_left 4 (Nat.ceil_mono (mul_le_mul_of_nonneg_left ha
      (by norm_num : (0:ℝ) ≤ 2)))).trans ht
    rw [← powerAt_nat]
    apply (high_comparison H M hD hp hr hs hm hl flag false (by positivity) ha le_rfl ht ht').trans
    refine (mul_le_mul_of_nonneg_left (high_cost hv M m p r n) (besovGain_pos hs l).le).trans_eq ?_
    rw [inv_pow,inv_pow,div_eq_mul_inv,pow_mul ((2:ℝ)^n),← pow_mul (2:ℝ) n 2,
      Nat.mul_comm n 2,pow_mul (2:ℝ) 2 n]
    norm_num only [show (2:ℝ)^2 = 4 by norm_num]
    unfold C
    ring
  have hi' : ((2^n:ℕ):ℝ) ≤ i := by exact_mod_cast hi
  cases c
  · simpa only [powerAt_nat] using step i false hi' (by linarith)
  · exact step _ _ (hi'.trans (hy i).1) (hy i).2

end Chaos
end Kawasaki
