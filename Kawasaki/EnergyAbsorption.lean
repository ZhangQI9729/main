import Kawasaki.EnergyError

/-! Absorption before taking expectations. The cutoff-dependent
factor and the small microscopic error remain on the right. -/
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
variable {A : ℝ}

def coercivity (D : ℝ) (p : ℕ) := min (1/2) (D/3/(2^p*8))

theorem coercivity_pos (hD : 0 < D) (p : ℕ) : 0 < coercivity D p := by
  unfold coercivity; positivity

theorem absorb {a X : ℝ} {e : ℕ} (ha : 0 < a) (hx : 0 ≤ X) (hb : 0 ≤ b) (he : 0 < e) :
    X * b^(e-1) ≤ a/2*b^e + X*(2/a*X)^(e-1) := by
  rcases le_total b (2/a*X) with h|h
  · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb h _) hx)
  have ht : X ≤ a/2*b := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a/2))
    exact le_of_eq (by field_simp)
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply (mul_le_mul_of_nonneg_right ht (pow_nonneg hb _)).trans
  rw [mul_assoc,← pow_succ',Nat.sub_add_cancel he]

theorem coercive_test (hQ : 0 < Q) (hD : 0 < D) (hp : Even p) (hp' : 2 ≤ p)
    (hy : ∑ i, y i = 0) (K : Kac (Grid N)) :
    coercivity D p * total K Q p y ≤ coercivity D p + diss K Q p y/2 +
      D/3 * testCov (y^(p-1)) (y^3) := by
  have he := lead hp hp' hy
  have hx := mul_le_mul_of_nonneg_left he (coercivity_pos hD p).le
  have ht : 0 ≤ testCov (y^(p-1)) (y^3) :=
    nonneg_of_mul_nonneg_right ((moment_nonneg _ _).trans he) (by positivity)
  have hm := (le_div_iff₀ (by positivity : (0:ℝ) < 2^p*8)).mp
    (show coercivity D p ≤ D/3/(2^p*8) from min_le_right _ _)
  unfold total
  linarith [mul_le_mul_of_nonneg_right hm ht,mul_le_mul_of_nonneg_right
    (show coercivity D p ≤ 1/2 from min_le_left _ _) (diss_nonneg K hQ hp hp' y)]

def energyPrice (D r B A : ℝ) (p : ℕ) (X e : ℝ) :=
  coercivity D p + (driftLoad D r A*X)*(2/coercivity D p*(driftLoad D r A*X))^(degree p-1) +
    errorCost D r B p*e

theorem Mixed.energy (h : Mixed ρ p L A) (hA : 0 < A) (hL : 0 < L)
    (H : Cutoff ρ) (hN : 16 ≤ N) (hp : Even p) (hp' : 2 ≤ p)
    (a : Critical K β Q δ m c B D r C) (hs : Shifts K Q p L)
    (hm : mag w.1 = m) (hy : ∑ i, w.2 i = 0) :
    work K β Q δ p w + (coercivity D p/2)*total K Q p w.2 ≤
      energyPrice D r B A p (wickSize ρ (-(gain p/2)) C (translated K δ m w))
        (δ*magnitudeAt K δ w^(p+4)) := by
  obtain ⟨b,he,hb⟩ := hs.cap a.hQ hp hp' hL w.2
  have hc := coercive_test a.hQ a.hD hp hp' hy K
  have hf := a.work_bound hm hp hp'
  have hd := h.drift hA H hN hb a.hD r C (translated K δ m w)
  have ht := absorb (coercivity_pos a.hD p) (mul_nonneg (driftLoad_pos a.hD hA r).le
    (zero_le_one.trans (wickSize_one ρ (-(gain p/2)) C (translated K δ m w)))) hb.pos.le
    (degree_pos hp')
  rw [← he] at ht
  unfold energyPrice
  linarith only [hc,hf,hd,ht]

end Kawasaki.Auxiliary
