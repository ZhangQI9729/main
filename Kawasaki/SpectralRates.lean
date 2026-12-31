import Kawasaki.SpectralTailNorm

/-! Equation (tailw) and its test-function consequences. The degree is m+1, including the degree-one endpoint. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m : ℕ} {u v w f : Grid N → ℝ} {η L B J : ℝ}

theorem div_degree (ha : 0 < η) (ha' : η < 1) (m : ℕ) :
    0 < η/(m+1:ℝ) ∧ η/(m+1:ℝ) < 1 :=
  ⟨by positivity,(div_lt_one (by positivity : (0:ℝ)<m+1)).mpr
    (ha'.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) m]))⟩

theorem tailw (hw : ∀ k, 0 ≤ w k) (he : ∀ k, w k ≤ B/(1+freqLen (centered k))^2)
    (hb : 0 < B) (hJ : 1 ≤ J) (ha : 0 < η) (ha' : η < 1) (m : ℕ) :
    let a := η/(m+1:ℝ)
    countNorm (1-η) (spread w w m) ≤ countNorm (1-a) w ^ (m+1) ∧
    countNorm (1-a) w ^ (m+1) ≤ spectralPrice B a ^ (m+1) ∧
    countNorm (1-a) (freqTail w J) ≤ spectralPrice B a * J^(-2*a) := by
  intro a
  obtain ⟨hs,hs'⟩ := div_degree ha ha' m
  rw [pow_succ (countNorm _ _)]
  refine ⟨spread_eta hw hw ha ha' m,?_,freqTail_count hw he hb hJ hs hs'⟩
  rw [← pow_succ]
  exact pow_le_pow_left₀ (countNorm_nonneg hw _) (spectral_count hw he hb hs hs') _

theorem spectral_walk (hw : ∀ k, 0 ≤ w k) (he : ∀ k, w k ≤ B/(1+freqLen (centered k))^2)
    (hb : 0 < B) (hf : ∀ k, 0 ≤ f k) (hf' : ∀ k, f k ≤ 1) (hF : ∑ k, f k ≤ L)
    (ha : 0 < η) (ha' : η < 1) (m : ℕ) (x : Grid N) :
    walk w f (m+1) x ≤ spectralPrice B (η/(m+1:ℝ)) ^ (m+1) * L^η := by
  rw [walk_test]
  obtain ⟨h₁,h₂,_⟩ := tailw hw he hb le_rfl ha ha' m
  have hl := (sum_nonneg fun k _ => hf k).trans hF
  exact (test_count (spread_nonneg hw hw m) hf hf' hF ha ha' _).trans
    (mul_le_mul_of_nonneg_right (h₁.trans h₂) (by positivity))

theorem spectral_difference (hw : ∀ k, 0 ≤ w k) (he : ∀ k, w k ≤ B/(1+freqLen (centered k))^2)
    (hb : 0 < B) (hf : ∀ k, 0 ≤ f k) (hf' : ∀ k, f k ≤ 1) (hF : ∑ k, f k ≤ L)
    (hv : ∀ k, 0 ≤ v k) (hl : ∀ k, v k ≤ w k)
    (hd : ∀ k, w k - v k ≤ freqTail w J k)
    (hJ : 1 ≤ J) (ha : 0 < η) (ha' : η < 1) (m : ℕ) (x : Grid N) :
    let a := η/(m+1:ℝ)
    walk w f (m+1) x - walk v f (m+1) x ≤
      (m+1:ℝ) * ((spectralPrice B a ^ (m+1) * J^(-2*a)) * L^η) := by
  intro a
  have hn := (sum_nonneg fun k _ => hf k).trans hF
  have hu := freqTail_nonneg hw J
  obtain ⟨hs,hs'⟩ := div_degree ha ha' m
  have h₁ := spectral_count hw he hb hs hs'
  have h₂ := freqTail_count hw he hb hJ hs hs'
  have h₃ := spectralPrice_pos hb hs hs'
  apply (walk_insert hv hl hf hd m x).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (test_count (spread_nonneg hw hu m) hf hf' hF ha ha' x).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_succ,mul_assoc]
  exact (spread_eta hw hu ha ha' m).trans (mul_le_mul
    (pow_le_pow_left₀ (countNorm_nonneg hw _) h₁ m) h₂ (countNorm_nonneg hu _) (pow_nonneg h₃.le _))

end Kawasaki.Chaos

