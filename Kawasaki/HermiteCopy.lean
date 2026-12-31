import Kawasaki.GaussianRecurrence

/-! A conditional-expectation identity that removes one Gaussian
factor from a Wick monomial. It only requires degrees up to four. -/
open MeasureTheory
namespace Kawasaki.AllLp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {R : Type*} [NormedRing R]

theorem npow {F : Ω → R} (h : AllLp P F) (n : ℕ) : AllLp P (fun w => F w ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (μ := P) (1:R))
  | succ n ih => simp_rw [pow_succ]; exact ih.mul h

theorem hermite {F : Ω → ℝ} (h : AllLp P F) (n : ℕ) (v : ℝ) :
    AllLp P (fun w => H n (F w) v) := by
  induction n using Nat.twoStepInduction with
  | zero => exact const _
  | one => exact h
  | more n hi hj => exact (h.mul hj).sub ((const _).mul hi)

end Kawasaki.AllLp
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace Kawasaki.Chaos
variable {ι τ Ω : Type} [Fintype ι] {u : ι → ℝ} {m p : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v B : ℝ} {X : Ω → ℝ}

theorem quartic (h : MeasurePreserving X P (Quadratic.law v)) (hv : 0 ≤ v)
    (a b c d e : ℝ) :
    (∫ w, a + b * X w + c * X w^2 + d * X w^3 + e * X w^4 ∂P) =
      a + c*v + e*(3*v^2) := by
  have hL : AllLp P X := fun p hp => (memLp_id_gaussianReal' p hp).comp_measurePreserving h
  have h₁ : (∫ w, X w ∂P) = 0 := by
    simpa using ((integral_map h.measurable.aemeasurable
      (measurable_id.aestronglyMeasurable (μ := P.map X))).symm.trans
      (by rw [h.map_eq,Quadratic.law]; exact integral_id_gaussianReal))
  have h₂ : (∫ w, X w^2 ∂P) = v := by simpa using gauss_pair h hv 0
  have h₃ : (∫ w, X w^3 ∂P) = 0 := by simpa [h₁] using gauss_pair h hv 1
  have h₄ : (∫ w, X w^4 ∂P) = 3*v^2 := by
    rw [gauss_pair h hv 2,h₂]
    norm_num; ring
  have hi := (AllLp.const (μ := P) a).add ((AllLp.const b).mul hL)
  have hj := hi.add ((AllLp.const c).mul (hL.npow 2))
  have hk := hj.add ((AllLp.const d).mul (hL.npow 3))
  rw [integral_add hk.integrable ((hL.npow 4).integrable.const_mul _),
    integral_add hj.integrable ((hL.npow 3).integrable.const_mul _),
    integral_add hi.integrable ((hL.npow 2).integrable.const_mul _),
    integral_add (integrable_const _) (hL.integrable.const_mul _)]
  simp [integral_const_mul,h₁,h₂,h₃,h₄]

theorem split_hermite (h : MeasurePreserving X P (Quadratic.law v)) (hv : 0 ≤ v)
    (hm : m ≤ 3) (z : ℝ) :
    (∫ w, (z+X w)*H m (z-X w) (2*v) ∂P) = H (m+1) z v := by
  have ht (a b c d e : ℝ) (he : ∀ x : ℝ,
      (z+x)*H m (z-x) (2*v) = a+b*x+c*x^2+d*x^3+e*x^4) :
      (∫ w, (z+X w)*H m (z-X w) (2*v) ∂P) = a+c*v+e*(3*v^2) := by
    simp_rw [he]
    exact quartic h hv a b c d e
  interval_cases m
  · rw [ht z 1 0 0 0 (by intro x; rw [H_zero]; ring),H_one]; ring
  · rw [ht (z^2) 0 (-1) 0 0 (by intro x; rw [H_one]; ring),H_two]; ring
  · rw [ht (z^3-2*v*z) (-z^2-2*v) (-z) 1 0 (by intro x; rw [H_two]; ring),H_three]; ring
  · rw [ht (z^4-6*v*z^2) (-2*z^3) (6*v) (2*z) (-1) (by intro x; rw [H_three]; ring),
      H_four]; ring

end Kawasaki.Chaos
