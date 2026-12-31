import Kawasaki.DriftHypotheses

/-! §6, p:renormalized-drift. Both regimes with explicit upstream hypotheses. -/
open Filter Real Finset
open scoped Topology
noncomputable section
namespace Kawasaki

/-- Fixed-mode consequence of e:exp. -/
def LowFrequency (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n))) (a b ν : ℝ)
    (s : Finset Frequency) :=
  ∀ i ∈ s, Tendsto (fun n => spectralGap (mesh (size n)) (accel a b (mesh (size n)))
    ((K n).symbol (index (size n) i))) atTop (𝓝 (ν * omega i))

namespace LatticeEstimates
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β q C : ℕ → ℝ} {m : ℕ → ℤ} {p : ∀ n, Grid (size n) → ℝ}
  {W : ∀ n, Config (Grid (size n)) → ℝ} {a d g b ζ c D M A ν L T : ℝ} {r : ℕ}
  {s : Finset Frequency} {z : Frequency → ℂ}

theorem critical_drift (h : LatticeEstimates size K β q m p W a d g (1/2) ζ c D M r)
    (hgap : LowFrequency size K a (1/2) ν s)
    (hC : ∀ᶠ n in atTop, |C n| ≤ L * (1 + |log (mesh (size n))|))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n))) (C n) A)
    (hm : ∀ᶠ n in atTop,
      (∀ i ∈ s, rms ((K n).gibbs (β n) (m n))
        ((K n).waveX (amplitude d (1/2) (mesh (size n))) i (z i)) ≤ T) ∧
      (∀ i ∈ s, rms ((K n).gibbs (β n) (m n))
        ((K n).waveH (amplitude d (1/2) (mesh (size n))) (C n) i (z i)) ≤ T)) :
    Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a (1/2) (mesh (size n)))
      (renormalizedError (K n) (β n) a d (1/2) (C n) ν A (d^2/(6*a)) s z)) atTop (𝓝 0) := by
  refine modal_convergence (R := fun _ => 1) (M := T) h.a_pos s z
    (h.estimates.mono fun _ hN => hN.2.1) (fun _ => zero_le_one)
    (by simpa only [mul_one] using hm) ?_ (h.expansion s z)
  intro i hi
  have ht := critical_modes h.mesh_limit (fun _ => mesh_pos _) h.a_pos hC hβ h.contact_bound
    ((omegaGrid_tendsto i).comp h.diverges) (hgap i hi)
  refine ⟨ht.1, ?_⟩
  have hu := ht.2.sub_const (-(d^2/(6*a))*omega i)
  rw [sub_self] at hu
  simpa only [mul_one] using hu

theorem stable_drift (h : LatticeEstimates size K β q m p W a d g b ζ c D M r)
    (hgap : LowFrequency size K a b ν s)
    (hz : ζ < 4*b-2)
    (hβ : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A))
    (hm : ∀ᶠ n in atTop, ∀ i ∈ s, rms ((K n).gibbs (β n) (m n))
      ((K n).waveX (amplitude d b (mesh (size n))) i (z i)) ≤ T) :
    Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n)))
      (renormalizedError (K n) (β n) a d b 0 ν A 0 s z)) atTop (𝓝 0) := by
  let R := fun n => mesh (size n) ^ (-ζ)
  have hr (n : ℕ) : 0 ≤ R n := (Real.rpow_pos_of_pos (mesh_pos _) _).le
  let Z (i : Frequency) := (g/d)^3 * ‖z i‖ * M
  let S := max T (∑ i ∈ s, |Z i|)
  refine modal_convergence (R := R) (M := S) h.a_pos s z
    (h.estimates.mono fun _ hN => hN.2.1) hr ?_ ?_ (h.expansion s z)
  · have hy := (eventually_all_finset s).mpr (fun i _ => h.stable_waveH i (z i))
    filter_upwards [hm,hy] with n h1 h2
    refine ⟨fun i hi => (h1 i hi).trans (le_max_left _ _), fun i hi => ?_⟩
    have hi' : Z i ≤ S := (le_abs_self _).trans ((single_le_sum
      (f := fun j => |Z j|) (fun _ _ => abs_nonneg _) hi).trans (le_max_right _ _))
    exact (h2 i hi).trans (mul_le_mul_of_nonneg_right hi' (hr n))
  intro i hi
  have ht := stable_modes h.mesh_limit (fun _ => mesh_pos _) h.a_pos h.b_hi hβ h.contact_bound
    ((omegaGrid_tendsto i).comp h.diverges) (hgap i hi) hz d
  refine ⟨ht.1, ?_⟩
  simpa only [neg_zero, zero_mul, sub_zero] using ht.2

end LatticeEstimates
end Kawasaki

