import Kawasaki.FullWick

/-! Section 4. Transfer from the stationary auxiliary law to the actual
canonical sums, without a change of measure or of the order of limits. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
namespace Ensemble
variable (S : Ensemble) {ρ : Plane → ℝ} {s t : ℝ} {q p j J n : ℕ}

theorem canonical_moments (H : Cutoff ρ)
    (F : ∀ n, Config (Grid (S.size n)) → Grid (S.size n) → ℝ)
    (h : ∀ s : ℝ, 0 < s → GridMom atTop S.P ρ (-s) (fun n w => F n w.1)) :
    extendedMoments H S.size S.K S.β S.m F := by
  intro s hs p
  by_cases hp : 0 < p
  · obtain ⟨A,hA,he⟩ := (h _ (half_pos hs)).ext H hs S.hn p hp
    refine ⟨A,hA,?_⟩
    filter_upwards [he,S.laws] with n hu hl
    rw [← hl.marginal (fun σ => ‖extendField H (-s) (F n σ)‖^p)]
    simp only [abs_norm] at hu
    exact hu.integral (hl.int ((continuous_of_discreteTopology
      (f := fun σ => ‖extendField H (-s) (F n σ)‖^p)).comp continuous_fst))
  · rw [show p = 0 by omega]
    simp only [pow_zero,mul_one]
    exact ⟨1,one_pos,Eventually.of_forall fun n => (S.K n).gibbs_sum_le _ _⟩

variable {S} (h : S.Regular)
include h

theorem Regular.prep0 (H : Cutoff ρ) (hq : q ≤ 3) :
    extendedMoments H S.size S.K S.β S.m
      (fun n => (S.K n).gridWick S.d (1/2) (S.C n) q) :=
  S.canonical_moments H _ (fun _ hs => h.full_mom H hs hq)

theorem Regular.prepX (H : Cutoff ρ) :
    extendedMoments H S.size S.K S.β S.m (fun n => (S.K n).gridX S.d (1/2)) :=
  by simpa only [Kac.gridWick,H_one] using h.prep0 H (by decide : 1 ≤ 3)

theorem Regular.prep1 (H : Cutoff ρ) (hq : q ≤ 3) :
    StaticApproximation H S.size S.K S.β S.m S.κ S.d (1/2) S.C q := by
  intro s hs r hr ε hε
  have hp := zero_lt_one.trans_le hr
  have hj : 0 < ⌈r⌉₊ := Nat.ceil_pos.mpr hp
  have he := (h.full_error H (half_pos hs) (Ψ := fun _ => ρ) (fun _ => H) hq).ext H hs S.size_iter
    ⌈r⌉₊ hj ((ε^r⁻¹)^⌈r⌉₊) (by positivity)
  filter_upwards [eventually_curry_iff.mp he] with J hJ
  filter_upwards [hJ,S.laws] with n hu hl
  let F := fun σ => extendField H (-s)
    ((S.K n).wickError ρ S.κ S.d (1/2) (S.C n) q J σ)
  let V := fun w : State (S.size n) => F w.1
  have hc : Continuous V := (continuous_of_discreteTopology (f := F)).comp continuous_fst
  have hx := hl.allLp hc
  have ha : lpNorm V ⌈r⌉₊ (S.P n) ≤ ε^r⁻¹ := by
    apply le_of_pow_le_pow_left₀ hj.ne' (by positivity)
    rw [hx.power_norm hj]
    simp only [abs_norm] at hu
    exact hu.integral (hl.int (hc.norm.pow _))
  rw [← hl.marginal (fun σ => ‖F σ‖^r)]
  exact (hx.lower_exponent hp (Nat.le_ceil r) ha).trans_eq (Real.rpow_inv_rpow hε.le hp.ne')

end Ensemble
end Kawasaki.Auxiliary
