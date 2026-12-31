import Kawasaki.RadiusComparison

/-! One dyadic estimate uniformly for every choice of a radius in each interval [i,i+1]. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

variable {b : Bool} {r : ℕ → ℝ}

def unitRadii (r : ℕ → ℝ) := ∀ i : ℕ, (i:ℝ) ≤ r i ∧ r i ≤ (i:ℝ)+1

theorem radius_cost (hv : 0 < V) (M : ℝ) (m p n : ℕ) :
    pointCost M m p (massCost V (sizeAt (n+1))) (changeCost V (2^n)) ≤
      pointCost M m p (2*ceilingCost V) V * ((n:ℝ)+1)^(2*(2*p)) * ((4:ℝ)⁻¹)^n := by
  have hl := zero_le_one.trans (mass_ge hv (sizeAt (n+1)))
  have hC := ceiling_pos hv
  have ht : 0 ≤ translationCost m M := sq_nonneg _
  apply le_trans (b := pointCost M m p (2*ceilingCost V*((n:ℝ)+1)) (V*((4:ℝ)⁻¹)^n))
  · rw [change_dyadic]
    unfold pointCost loss
    gcongr
    refine (mass_dyadic hv _).trans ?_
    push_cast
    nlinarith [mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) n)]
  apply le_of_eq
  unfold pointCost loss
  rw [show 2*(2*p) = 4*p by omega,pow_mul]
  simp only [mul_pow]
  ring

def radiusPair (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (r : ℕ → ℝ)
    (flag : Bool) (i : ℕ) :=
  if flag then powerAt H s D m b (r i) else power H s D m false i

theorem radius_window (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) (b : Bool) (hr : unitRadii r)
    (hp : 0 < p) (hs : 4 < s*(2*p:ℕ)) (hm : m ≤ 4) (hl : SamplingAt l) :
    WindowEstimate (Wick.reference M D) (radiusPair H (-s) D m b r) (2*p)
      (besovCost s p l * pointCost M m p (2*ceilingCost (scale D)) (scale D)) := by
  have hv : 0 < scale D := by unfold scale; positivity
  refine ⟨?_,by omega,mul_nonneg (besovCost_pos hs l).le
    (pointCost_nonneg _ _ _ _ hv.le),?_⟩
  · intro flag i
    cases flag
    · exact power_lp H M (-s) D m false i
    · exact powerAt_lp (free_coordinate M D) H (-s) D m b (r i)
  intro n flag i hi hj
  have step (R : ℝ) (c : Bool) (ha : ((2^n:ℕ):ℝ) ≤ R) (hb : R ≤ (i:ℝ)+1) :
      (∫ z, ‖powerAt H (-s) D m c R z -
        power H (-s) D m false (2^n) z‖^(2*p) ∂Wick.reference M D) ≤
      (besovCost s p l * pointCost M m p (2*ceilingCost (scale D)) (scale D)) *
        ((n:ℝ)+1)^(2*(2*p)) * ((4:ℝ)⁻¹)^n := by
    have ht : 4*⌈2*R⌉₊ ≤ sizeAt (n+1) := by
      have hu : ⌈2*R⌉₊ ≤ 2*(i+1) := Nat.ceil_le.mpr (by push_cast; linarith)
      have hx : 0 < (2:ℕ)^(n+1) := by positivity
      unfold sizeAt
      omega
    have ht' := (Nat.mul_le_mul_left 4 (Nat.ceil_mono (mul_le_mul_of_nonneg_left ha
      (by norm_num : (0:ℝ) ≤ 2)))).trans ht
    rw [← powerAt_nat]
    apply (radius_comparison H M hD hp hs hm hl c false (by positivity) ha le_rfl ht ht').trans
    exact (mul_le_mul_of_nonneg_left (radius_cost hv M m p n)
      (besovCost_pos hs l).le).trans_eq (by ring)
  have hi' : ((2^n:ℕ):ℝ) ≤ i := by exact_mod_cast hi
  cases flag
  · simpa only [powerAt_nat] using step i false hi' (by linarith)
  · exact step _ _ (hi'.trans (hr i).1) (hr i).2

end Chaos

end Kawasaki

