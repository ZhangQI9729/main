import Kawasaki.RadiusMoments

/-! Polynomial growth at fixed radius from the Hermite recursion and the finite Fourier representation. -/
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

theorem cut_growth (H : Cutoff ρ) (b : Bool) (R : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ x : Little H (-1), ‖cutAt ρ b R (Kawasaki.coeff H _ x)‖ ≤ C * ‖x‖ := by
  refine ⟨∑ k ∈ freqBox ⌈2*R⌉₊, ‖(radiusMask ρ b R k : ℂ)‖ * coefficientCost (-1) k,
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (coefficientCost_nonneg _ _),fun x => ?_⟩
  rw [cutAt,project,trigSum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_smul,charT_norm,mul_one,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (coeff_norm H _ x k) (norm_nonneg _)

theorem hermite_growth {E : Type} [NormedAddCommGroup E] {f : E → C(Torus,ℂ)}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x : E, ‖f x‖ ≤ C * ‖x‖) (m : ℕ) (c : ℝ) :
    ∃ B ≥ (0:ℝ), ∀ x : E, ‖hermiteT m (f x) c‖ ≤ B * (1 + ‖x‖)^m := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨1,zero_le_one,fun _ => by simp [hermiteT]⟩
  | one =>
    refine ⟨C,hC,fun x => (hf x).trans ?_⟩
    rw [pow_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC
  | more n hn hn' =>
    obtain ⟨B,hb,h₁⟩ := hn
    obtain ⟨A,ha,h₂⟩ := hn'
    let d := ((n:ℂ)+1)*c
    refine ⟨C*A+‖d‖*B,by positivity,fun x => ?_⟩
    rw [hermiteT,add_mul (C*A)]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ?_)
    · refine (mul_le_mul (hf x) (h₂ x) (norm_nonneg _) (by positivity)).trans ?_
      rw [pow_succ _ (n+1)]
      calc
        _ = C*A*(1+‖x‖)^(n+1)*‖x‖ := by ring
        _ ≤ C*A*(1+‖x‖)^(n+1)*(1+‖x‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (h₁ x) (norm_nonneg _)).trans (by
        rw [← mul_assoc]; gcongr <;> linarith [norm_nonneg x])

end Chaos

end Kawasaki

