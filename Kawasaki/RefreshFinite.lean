import Kawasaki.RefreshSmall

/-! Concrete choice of threshold, time step and length. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}
variable {u : Spectrum} {m : ℤ} {n : ℕ}
variable {ρ : Plane → ℝ} {c : ℂ} {j p J : ℕ} {s : ℝ}

variable {c C T B U γ : ℝ}
theorem finite_grid (H : Cutoff ρ) (hJ : SamplingAt J) (hp : 0 < p) (hsp : 2 < s*p)
    (ha : 0 < A) (hE : Embeds H s A) (hN : 16 ≤ N)
    (hl : 0 < l) (hT : 0 < T) (hB : 0 < B)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (h1 : 1 ≤ Q) (h2 : l/Q ≤ 1) (h3 : l/Q ≤ c/2)
    (hn : 16/(auxFloor*l) ≤ Fintype.card (Grid N)) (ha' : 2*A^p ≤ Fintype.card (Grid N))
    (hk : K.TranslationInvariant) (hr : RateBounds K Q β l L)
    (hg : UniformGap K γ c C) (hβ : |β| ≤ 2) (hβ' : |β-1| ≤ c/2)
    (hv : ∀ i, InBox N i → 0 ≤ K.auxVariance Q β i ∧
      K.auxVariance Q β i ≤ 4*T/(1+freqLen i)^2)
    (hw : ∑ i ∈ freqBox N, K.auxVariance Q β i ≤ 8*T*width N)
    (hS : ∑ k, |K.symbol k| ≤ B*Q) (hb : B*δ ≤ 1/4)
    (hU : U = multiplierCost T p) (hu : 1 ≤ U * width N)
    (he : (B+16*T)*(2*(9*U)^3 * (Q*δ^2*width N^4)+4*rateCost*(δ*width N)) ≤ 1)
    (hgibbs : ∑ σ, K.gibbs β m σ = 1)
    (hM : ∀ σ : Config (Grid N), mag σ = m → |spinMean σ / δ| ≤ M)
    (hm : M*δ ≤ 1/2) (hm' : M/slopeMin 1 ≤ U*width N) :
    ∑ σ, K.gibbs β m σ * ‖extendField H (-s) (fun x => K.field σ x / δ)‖^p ≤
      bound A M (4*T) s p J := by
  have hx := gap_of_rates hk hr hg h1 hl h2 h3 hβ hβ'
  have hs : Scheme K β (stepSize N) m :=
    ⟨hgibbs,hβ,(step_bounds N).1,(step_bounds N).2.2,
      fun σ hσ => (spin_mass σ hd (hM σ hσ) hm hm').1⟩
  have hu' : 0 < U := by rw [hU,multiplierCost]; have := mgfCost_pos; positivity
  have hl' : l ≤ Q := by simpa only [_root_.one_mul] using
    (div_le_iff₀ (zero_lt_one.trans_le h1)).mp h2
  apply hx.canonical hs hd hQ (small_symbol hQ hd hS hb) H
    (by positivity : 0 ≤ 4*T) (fun i hi => hv i (mem_freqBox.mp hi))
    hJ hp hsp ha hE hN hu hw (invariant_region hQ hd hB hu' hT hS hw he)
    (fun σ hσ => (spin_mass σ hd (hM σ hσ) hm hm').2) hM
    (transient_bound hl hl' hQ h1 hd hn)
  rw [hU]
  exact threshold ha hd (hQ ▸ h1) hd' ha' T

theorem reduce_order (h : Cutoff ρ) (s : ℝ) (K : Kac (Grid N)) (β : ℝ) (m : ℤ)
    (f : Config (Grid N) → Grid N → ℝ) {p q : ℕ} (hq : q ≤ p) :
    ∑ σ, K.gibbs β m σ * ‖extendField h (-s) (f σ)‖^q ≤
      1 + ∑ σ, K.gibbs β m σ * ‖extendField h (-s) (f σ)‖^p := by
  apply le_trans _ (add_le_add (K.gibbs_sum_le β m) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro σ _
  rw [← mul_one_add]
  apply mul_le_mul_of_nonneg_left _ (K.gibbs_nonneg β m σ)
  rcases le_total ‖extendField h (-s) (f σ)‖ 1 with he|he
  · exact le_add_of_le_of_nonneg (pow_le_one₀ (norm_nonneg _) he) (by positivity)
  exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ he hq)

end Kawasaki.Refresh
