import Kawasaki.DriftCoefficients

/-! §6, p:renormalized-drift. Passing from finitely many scalar coefficient
limits to the dual norm. Each term is evaluated on its own canonical sector. -/
open Filter Real Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {N : ℕ}

theorem test_bounds (s : Finset Frequency) (c : Frequency → ℂ) :
    ∃ L : ℝ, 0 < L ∧ ∀ N : ℕ,
      (∀ j x, |grad (mesh N) (axes N j) (gridPoly N s c) x| ≤ L) ∧
      (∀ x, |lap (mesh N) (axes N) (gridPoly N s c) x| ≤ L) := by
  let R (i : Frequency) := ∑ j, ‖c i‖ * (2 * |angle i j|)
  let T (i : Frequency) := omega i * ‖c i‖
  have hr (i) : 0 ≤ R i := sum_nonneg fun _ _ => by positivity
  have ht (i) : 0 ≤ T i :=
    mul_nonneg (sum_nonneg fun _ _ => by positivity) (norm_nonneg _)
  have hu : 0 ≤ ∑ i ∈ s, (R i + T i) := sum_nonneg fun i _ => add_nonneg (hr i) (ht i)
  refine ⟨1 + ∑ i ∈ s, (R i + T i), by positivity, fun N => ⟨?_,?_⟩⟩
  · intro j x
    unfold gridPoly
    rw [grad_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans
      (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)))
    exact (grad_wave i j (c i) x).trans ((single_le_sum
      (f := fun j => ‖c i‖ * (2 * |angle i j|)) (fun _ _ => by positivity)
      (mem_univ j)).trans (le_add_of_nonneg_right (ht i)))
  · intro x
    unfold gridPoly
    rw [lap_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans
      (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)))
    exact (lap_wave_bound i (c i) x).trans (le_add_of_nonneg_left (hr i))

namespace Kac
variable (K : Kac (Grid N)) (β q α δ C ν A χ : ℝ) (m : ℤ)

theorem modal_difference (hk : K.TranslationInvariant) (s : Finset Frequency)
    (c : Frequency → ℂ) :
    K.drift0 β q (axes N) (mesh N) α δ (gridPoly N s c) -
      K.limitingDrift δ C ν A χ s c =
    ∑ i ∈ s, ((K.firstCoeff β q α δ C i - (-ν*(omega i)^2+A*omega i)) • K.waveX δ i (c i)
      + (K.thirdCoeff β α δ i - (-χ*omega i)) • K.waveH δ C i (c i)) := by
  ext σ
  simp only [Pi.sub_apply, K.drift0_sum, K.drift0_wave β q α δ C hk, K.limitingDrift_sum,
    ← sum_sub_distrib, sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem modal_bound (hα : 0 < α) (hk : K.TranslationInvariant)
    (s : Finset Frequency) (c : Frequency → ℂ) {M R : ℝ}
    (hx : ∀ i ∈ s, rms (K.gibbs β m) (K.waveX δ i (c i)) ≤ M)
    (hy : ∀ i ∈ s, rms (K.gibbs β m) (K.waveH δ C i (c i)) ≤ M * R) :
    K.resNorm β m (bonds (axes N)) α
      (K.drift0 β q (axes N) (mesh N) α δ (gridPoly N s c) -
        K.limitingDrift δ C ν A χ s c) ≤
    ∑ i ∈ s, (|K.firstCoeff β q α δ C i - (-ν*(omega i)^2+A*omega i)| * M +
      (|K.thirdCoeff β α δ i - (-χ*omega i)| * R) * M) := by
  rw [K.modal_difference β q α δ C ν A χ hk]
  apply (K.resNorm_sum β m _ hα _ _).trans
  refine sum_le_sum fun i hi => ?_
  apply (K.resNorm_add β m _ hα _ _).trans
  rw [K.resNorm_smul β m _ hα, K.resNorm_smul β m _ hα, mul_right_comm _ R M, mul_assoc _ M R]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((K.resNorm_rms β m _ hα _).trans (hx i hi)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((K.resNorm_rms β m _ hα _).trans (hy i hi)) (abs_nonneg _))

end Kac

def renormalizedError (K : Kac (Grid N)) (β a d b C ν A χ : ℝ) (s : Finset Frequency)
    (c : Frequency → ℂ) :=
  let ε := mesh N
  let α := accel a b ε
  let δ := amplitude d b ε
  K.generator β (bonds (axes N)) α (K.fieldTest ε δ (gridPoly N s c)) -
    K.limitingDrift δ C ν A χ s c

theorem modal_convergence {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {β q C R : ℕ → ℝ} {m : ℕ → ℤ} {a d b ν A χ M : ℝ}
    (ha : 0 < a) (s : Finset Frequency) (c : Frequency → ℂ)
    (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant)
    (hr : ∀ n, 0 ≤ R n)
    (hm : ∀ᶠ n in atTop,
      (∀ i ∈ s, rms ((K n).gibbs (β n) (m n))
        ((K n).waveX (amplitude d b (mesh (size n))) i (c i)) ≤ M) ∧
      (∀ i ∈ s, rms ((K n).gibbs (β n) (m n))
        ((K n).waveH (amplitude d b (mesh (size n))) (C n) i (c i)) ≤ M * R n))
    (hcoeff : ∀ i ∈ s,
      Tendsto (fun n => (K n).firstCoeff (β n) (q n) (accel a b (mesh (size n)))
        (amplitude d b (mesh (size n))) (C n) i) atTop (𝓝 (-ν*(omega i)^2+A*omega i)) ∧
      Tendsto (fun n => ((K n).thirdCoeff (β n) (accel a b (mesh (size n)))
        (amplitude d b (mesh (size n))) i - (-χ*omega i)) * R n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n))) (driftError (K n) (β n) (q n) a d b
        (gridPoly (size n) s c))) atTop (𝓝 0)) :
    Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n)))
      (renormalizedError (K n) (β n) a d b (C n) ν A χ s c)) atTop (𝓝 0) := by
  let r (n : ℕ) (i : Frequency) :=
    let ε := mesh (size n)
    let α := accel a b ε
    let δ := amplitude d b ε
    |(K n).firstCoeff (β n) (q n) α δ (C n) i - (-ν*(omega i)^2 + A*omega i)| * M +
    |(K n).thirdCoeff (β n) α δ i - (-χ*omega i)| * R n * M
  have ht : Tendsto (fun n => ∑ i ∈ s, r n i) atTop (𝓝 0) := by
    have hsum : (∑ _i ∈ s, (0:ℝ)) = 0 := sum_const_zero
    rw [← hsum]
    refine tendsto_finset_sum _ fun i hi => ?_
    obtain ⟨hx,hy⟩ := hcoeff i hi
    have hu := ((hx.sub_const (-ν*(omega i)^2+A*omega i)).abs.mul_const M).add
      (hy.abs.mul_const M)
    simpa only [r, sub_self, abs_zero, zero_mul, add_zero, abs_mul, abs_of_nonneg (hr _)] using hu
  have hα (n) : 0 < accel a b (mesh (size n)) := by
    have := mesh_pos (size n); unfold accel; positivity
  have h := hfirst.add ht
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n =>
    (K n).resNorm_nonneg _ _ _ _ (hα n) _) ?_ h
  filter_upwards [hk, hm] with n hn hmn
  dsimp only [renormalizedError]
  rw [← sub_add_sub_cancel _ ((K n).drift0 (β n) (q n) (axes (size n)) (mesh (size n))
    (accel a b (mesh (size n))) (amplitude d b (mesh (size n))) (gridPoly (size n) s c))]
  exact ((K n).resNorm_add _ _ _ (hα n) _ _).trans (add_le_add_right
    ((K n).modal_bound _ _ _ _ _ _ _ _ _ (hα n) hn s c hmn.1 hmn.2) _)

end Kawasaki

