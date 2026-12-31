import Kawasaki.EnergyExistence

/-! Dyadic tail estimate uniform in p. Finiteness of the limiting
moment follows by Fatou along an almost surely convergent subsequence. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos RealMode
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {N m p J l n : ℕ}

variable {E : Spectrum → ℝ} {K : ℝ}

def modulus (K : ℝ) (p n : ℕ) := (1+K)*(p:ℝ)^2*((3:ℝ)/4)^n

theorem modulus_pos (hK : 0 < K) (hp : 0 < p) (n : ℕ) : 0 < modulus K p n := by
  unfold modulus; positivity

theorem modulus_bound (hK : 0 < K) (p n : ℕ) :
    K*(p:ℝ)^4*((2:ℝ)⁻¹)^n ≤ (modulus K p n)^2 := by
  rw [modulus,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n,pow_mul ((3:ℝ)/4) 2 n]
  gcongr <;> nlinarith

theorem Increment.norm (h : Increment M D m K) (hK : 0 < K) (H : Cutoff ρ)
    (hp : 0 < p) (n : ℕ) :
    lpNorm (sharpEnergy D m (2^(n+1)) - sharpEnergy D m (2^n))
      ((↑(2*p:ℕ)):ℝ≥0∞) (reference M D) ≤ modulus K p n := by
  have hi : AllLp (reference M D) (sharpEnergy D m (2^(n+1)) - sharpEnergy D m (2^n)) :=
    (sharp_lp H _ _ _ _).sub (sharp_lp H _ _ _ _)
  apply le_of_pow_le_pow_left₀ (by omega : 2*p ≠ 0) (modulus_pos hK hp n).le
  rw [abs_power (by omega) hi,pow_mul (modulus K p n)]
  simp only [Pi.sub_apply,(even_two_mul p).pow_abs]
  exact (h n _ p (Nat.pow_le_pow_right (by decide) n.le_succ) le_rfl hp).trans
    (pow_le_pow_left₀ (by positivity) (modulus_bound hK p n) _)

theorem Increment.far (h : Increment M D m K) (hK : 0 < K) (H : Cutoff ρ)
    (hp : 0 < p) (hn : n ≤ l) :
    (∫ x, (sharpEnergy D m (2^l) x-sharpEnergy D m (2^n) x)^(2*p) ∂reference M D) ≤
      (4*modulus K p n)^(2*p) := by
  let F (i : ℕ) := sharpEnergy D m (2^i)
  have hi (i j) : AllLp (reference M D) (F i - F j) :=
    (sharp_lp H _ _ _ _).sub (sharp_lp H _ _ _ _)
  have he := abs_power (by omega : 0 < 2*p) (hi l n)
  simp only [Pi.sub_apply,(even_two_mul p).pow_abs] at he
  apply he.symm.le.trans
  apply pow_le_pow_left₀ lpNorm_nonneg
  rw [← Finset.sum_Ico_sub F hn]
  apply (lpNorm_sum_le (fun i _ => hi (i+1) i _ (by finiteness))
    (by exact_mod_cast (show 1 ≤ 2*p by omega))).trans
  apply (Finset.sum_le_sum (fun i _ => h.norm hK H hp i)).trans
  rw [show (∑ i ∈ Finset.Ico n l, modulus K p i) =
      (1+K)*(p:ℝ)^2 * ∑ i ∈ Finset.Ico n l, ((3:ℝ)/4)^i from (Finset.mul_sum _ _ _).symm,
    geom_sum_Ico (by norm_num : (3:ℝ)/4 ≠ 1) hn,modulus]
  rw [show (3:ℝ)/4-1 = -1/4 by norm_num]
  linarith [show 0 ≤ (1+K)*(p:ℝ)^2*((3:ℝ)/4)^l by positivity]

theorem EnergyLimit.tail (he : EnergyLimit M D m E) (H : Cutoff ρ) (hD : 0 < D)
    (hm : m ≤ 4) :
    ∃ B > 0, ∀ n p : ℕ, 0 < p →
      (∫ x, (E x-sharpEnergy D m (2^n) x)^(2*p) ∂reference M D) ≤
        (B*(p:ℝ)^2*((3:ℝ)/4)^n)^(2*p) := by
  obtain ⟨K,hK,h⟩ := uniform_increment H M hD hm
  obtain ⟨u,hu,hl⟩ := (he.probability.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by decide : 1 < (2:ℕ)))).exists_seq_tendsto_ae
  refine ⟨4*(1+K),by positivity,fun n p hp => ?_⟩
  rw [show 4*(1+K)*(p:ℝ)^2*((3:ℝ)/4)^n = 4*modulus K p n by unfold modulus; ring]
  exact (fatou_moment (f := fun i x =>
      (sharpEnergy D m (2^(u i)) x-sharpEnergy D m (2^n) x)^(2*p))
    (fun i => ((sharp_meas _ _ _).sub (sharp_meas _ _ _)).pow_const _)
    (fun _ _ => (even_two_mul p).pow_nonneg _)
    (fun i => (((sharp_lp H _ _ _ _).sub (sharp_lp H _ _ _ _)).npow _).integrable)
    ((hu.tendsto_atTop.eventually (eventually_ge_atTop n)).mono fun _ hl' =>
      h.far hK H hp hl') ((he.1.sub (sharp_meas _ _ _)).pow_const _)
    (hl.mono fun _ hx => (hx.sub tendsto_const_nhds).pow _)).2

end Kawasaki.Wick
