import Kawasaki.RefreshScales

/-! The invariant region closes at every fixed exponent b > 1/2.
The term multiplying the cube is Q δ², not Q δ. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

open Filter
open scoped Topology
variable {a b d c B C T γ : ℝ} {size : ℕ → ℕ}

theorem invariant_region (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    (hS : ∑ k, |K.symbol k| ≤ A*Q)
    (hw : ∑ i ∈ freqBox N, K.auxVariance Q β i ≤ 8*T*width N)
    (he : (A+16*T)*(2*(9*B)^3 * (Q*δ^2*width N^4)+4*rateCost*(δ*width N)) ≤ 1) :
    cost N δ (B*width N) * ∑ i ∈ freqBox N, envelope K Q β i ≤ δ := by
  have hp := zero_lt_one.trans_le (width_one N)
  have hq : 0 < Q := by rw [hQ]; positivity
  have hs : ∑ i ∈ freqBox N, envelope K Q β i ≤ (A+16*T)*Q*width N := by
    rw [envelope_sum]
    linarith [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Q),
      le_mul_of_one_le_right (show 0 ≤ A*Q by positivity) (width_one N)]
  have hc : 0 ≤ cost N δ (B*width N) := by
    have := rateCost_pos; unfold cost; positivity
  apply (mul_le_mul_of_nonneg_left hs hc).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_right he hδ.le).trans_eq (_root_.one_mul _))
  rw [cost,hQ]
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  exact le_of_eq (by field_simp)

theorem close_region (hn : Tendsto size atTop atTop) (hb : 1/2 < b) (d A B T : ℝ) :
    ∀ᶠ n in atTop, (A+16*T)*(2*(9*B)^3 *
      (fluctScale d b (mesh (size n))*amplitude d b (mesh (size n))^2*width (size n)^4)+
      4*rateCost*(amplitude d b (mesh (size n))*width (size n))) ≤ 1 := by
  have he := (((fourth_width hn hb d).const_mul (2*(9*B)^3)).add
    (((scaled_width hn (show 0 < b by linarith)).const_mul d).const_mul
      (4*rateCost))).const_mul (A+16*T)
  simp only [mul_zero,add_zero] at he
  simpa only [amplitude,mul_assoc] using he.eventually (ge_mem_nhds zero_lt_one)

theorem small_symbol (hQ : Q = Fintype.card (Grid N)*δ^2) (hd : 0 < δ)
    (hS : ∑ k, |K.symbol k| ≤ A*Q) (h : A*δ ≤ 1/4) :
    ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4 := by
  apply hS.trans
  rw [hQ]
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Fintype.card (Grid N)*δ)]

theorem spin_mass (σ : Config (Grid N)) (hδ : 0 < δ) (h : |spinMean σ / δ| ≤ M)
    (h1 : M*δ ≤ 1/2) (h2 : M/slopeMin 1 ≤ V) :
    |spinMean σ| ≤ 1/2 ∧ atanh |spinMean σ| ≤ δ*V := by
  rw [abs_div,abs_of_pos hδ,div_le_iff₀ hδ] at h
  refine ⟨h.trans h1,(atanh_le (h.trans h1)).trans ?_⟩
  rw [div_le_iff₀ (slopeMin_pos _)] at h2 ⊢
  linarith [mul_le_mul_of_nonneg_right h2 hδ.le]

end Kawasaki.Refresh
