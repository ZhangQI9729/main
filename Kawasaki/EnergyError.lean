import Kawasaki.ProjectedDrift

/-! Both differences in the energy identity are negligible in mean.
They are bounded pointwise by one power of the critical amplitude
times a fixed polynomial of the rough sup norms. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
variable {u v b L : ℝ}

def work (K : Kac (Grid N)) (β Q δ : ℝ) (p : ℕ) (w : State N) :=
  av (fun i => w.2 i^(p-1)*velocity K β 1 Q δ w.1 w.2 i)

def errorCost (D r B : ℝ) (p : ℕ) :=
  2*residualCost D r B + p*forceCost D r B^2/D

theorem work_eq (K : Kac (Grid N)) (β Q δ : ℝ) (p : ℕ) (w : State N)
    (hs : |spinMean w.1| < 1) :
    work K β Q δ p w = -diss K Q p w.2 +
      testCov (w.2^(p-1)) (force K β 1 Q δ w.1) -
      bond K (w.2^(p-1)) (force K β 1 Q δ w.1) := by
  rw [testCov_center _ (force_center _ _ _ _ _ hs)]
  simp only [work,velocity,Pi.add_apply,relax,one_mul,mul_add,mul_left_comm _ Q,mul_sub,
    av_add,av_mul,av_sub,diss,bond,Pi.pow_apply]
  ring

namespace Critical
variable (a : Critical K β Q δ m c B D r C)
include a

omit a in
theorem force_test (hm : mag w.1 = m) (f : Grid N → ℝ) :
    testCov f (force K β 1 Q δ w.1) =
      testCov f (fun i => polynomialForce D r C ((w.2+translated K δ m w) i)) +
      testCov f (residual K β Q δ D r C w.1) := by
  rw [← translated_eq _ _ hm]
  have he : residual K β Q δ D r C w.1 = fun i =>
      (force K β 1 Q δ w.1 i - Q/δ*K.chemical β w.1) -
        polynomialForce D r C (K.rescaled δ w.1 i) := rfl
  rw [he,testCov_sub,testCov_sub,testCov_const]
  ring

theorem work_bound (hm : mag w.1 = m) (hp : Even p) (hp' : 2 ≤ p) :
    work K β Q δ p w + diss K Q p w.2/2 ≤
      testCov (w.2^(p-1)) (fun i => polynomialForce D r C ((w.2+translated K δ m w) i)) +
      errorCost D r B p * (δ * magnitudeAt K δ w^(p+4)) := by
  let b := magnitudeAt K δ w
  have hb : 0 < b := zero_lt_one.trans_le (size_one K δ w)
  have hd := a.hd
  have hD := a.hD
  have hy (i) : |w.2 i| ≤ b := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w.2 i).trans ((rough_Y K δ w).trans (rough_le _ _ _))
  have hr := testCov_bound (f := w.2^(p-1)) (fun i => by
    rw [Pi.pow_apply,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) (p-1))
    (a.residual_bound hm) (by positivity)
  have hf := bond_error K a.hQ hp hp' hb.le hy (a.force_bound hm)
  have hu : 2*b^(p-1)*(residualCost D r B*(δ*b^5)) +
        ((p:ℝ)*b^(p-2))*(forceCost D r B*b^3)^2/Q ≤
      errorCost D r B p * (δ*b^(p+4)) := by
    have hv : (p:ℝ)*forceCost D r B^2/Q ≤ (p:ℝ)*forceCost D r B^2/D*δ := by
      have hQ := a.hQ
      generalize forceCost D r B = V
      rw [div_mul_eq_mul_div,div_le_div_iff₀ hQ hD,← a.strength]
      have hx := mul_le_of_le_one_right (by positivity : 0 ≤ (p:ℝ)*V^2*Q*δ) a.unit
      linarith
    have he := mul_le_mul_of_nonneg_right hv (pow_nonneg hb.le (p+4))
    unfold errorCost
    have h1 : b^(p-1)*b^5 = b^(p+4) := by rw [← pow_add]; congr 1; omega
    have h2 : b^(p-2)*b^6 = b^(p+4) := by rw [← pow_add]; congr 1; omega
    linear_combination he + 2*residualCost D r B*δ*h1 + (p:ℝ)*forceCost D r B^2/Q*h2
  rw [work_eq _ _ _ _ _ _ (by linarith [a.spin hm]),force_test (K := K) (β := β) (Q := Q) (δ := δ) (D := D) (r := r) (C := C) hm]
  unfold b at hu hr hf
  linarith only [hu,(abs_le.mp hr).2,(abs_le.mp hf).1]

end Critical
end Kawasaki.Auxiliary
