import Kawasaki.PolynomialEstimate

/-! Polynomial expectations transfer with one factor of δ and a
power of the logarithm determined by the degree. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}
variable {d : ℕ} {A : ℝ} {F : (Grid N → ℝ) → ℝ}

def polyCost (B c D r : ℝ) (d : ℕ) := ∑ p ∈ range (d+1), siteCost B c D r p

theorem polyCost_ge (hB : 0 < B) (hc : 0 < c) (hD : 0 < D) (r : ℝ) (hp : p ≤ d) :
    siteCost B c D r p ≤ polyCost B c D r d :=
  single_le_sum (fun i _ => (siteCost_pos hB hc hD r i).le) (mem_range.mpr (by omega))

theorem polyCost_pos (hB : 0 < B) (hc : 0 < c) (hD : 0 < D) (r : ℝ) (d : ℕ) :
    0 < polyCost B c D r d := (siteCost_pos hB hc hD r d).trans_le (polyCost_ge hB hc hD r le_rfl)

variable (a : Critical K β Q δ m c B D r C) (h : Rough K β Q δ m B D r P)

include h in
theorem Rough.sites (i : Grid N) : AllLp P (fun w => noise K δ w i) :=
  h.allLp ((continuous_apply i).comp (noise_cont _ _))

include a in
theorem Critical.sites (i : Grid N) :
    AllLp (gaussianMeasure K Q) (fun z => gaussianGrid N 1 z i) := lin_lp a.cov.nonnegative _

include a h
theorem Rough.polynomial (hf : Expansion F d A) :
    |(∫ w, F (noise K δ w) ∂P) - (∫ z, F (gaussianGrid N 1 z) ∂gaussianMeasure K Q)| ≤
      A * (polyCost B c D r d * δ * width N^(d+1)) := by
  obtain ⟨τ,t,b,g,hd,hb,he⟩ := hf
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => ((g i).allLp h.sites).integrable.const_mul _),
    integral_finset_sum _ (fun i _ => ((g i).allLp a.sites).integrable.const_mul _),
    ← sum_sub_distrib]
  have hw := width_one N
  have hw' := zero_lt_one.trans_le hw
  have hc := polyCost_pos a.hB a.pos a.hD r d
  have hδ := a.hd
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [integral_const_mul,integral_const_mul,← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (Rough.site_product a h (g i).site).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (polyCost_ge a.hB a.pos a.hD r (hd i)) hδ.le)
      (pow_le_pow_right₀ hw (Nat.add_le_add_right (hd i) 1)) (by positivity) (by positivity))

theorem Rough.poly_moment (hf : Expansion F d A) (p : ℕ) :
    (∫ w, F (noise K δ w)^p ∂P) ≤ (∫ z, F (gaussianGrid N 1 z)^p ∂gaussianMeasure K Q) +
      A^p * (polyCost B c D r (d*p) * δ * width N^(d*p+1)) := by
  exact sub_le_iff_le_add'.mp (abs_le.mp (Rough.polynomial a h (hf.pow p))).2

end Kawasaki.Auxiliary
