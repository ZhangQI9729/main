import Kawasaki.RefreshEmbedding

/-! An explicit finite-grid canonical moment estimate. All its inputs
are deterministic bounds on the parameters and on the Fourier symbol. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}
variable {u : Spectrum} {m : ℤ} {n : ℕ}
variable {ρ : Plane → ℝ} {c : ℂ} {j p J : ℕ} {s : ℝ}

def bound (A M V s : ℝ) (p J : ℕ) :=
  2^p*((A*(2+M))^p + fieldCost s V p J) + 1

theorem bound_pos (ha : 0 < A) (hm : 0 ≤ M) (V : ℝ) (J : ℕ) (hp : 2 < s*p) :
    0 < bound A M V s p J := by
  have := fieldCost_pos V J hp
  unfold bound; positivity

namespace Gap
variable (h : Gap K β t l) (hs : Scheme K β t m)
    (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hL : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)
    (H : Cutoff ρ) (hV : 0 ≤ V)
    (hv : ∀ i ∈ freqBox N, 0 ≤ K.auxVariance Q β i ∧
      K.auxVariance Q β i ≤ V/(1+freqLen i)^2)
include h hs hd hQ hL H hV hv

theorem canonical {W U : ℝ} (hJ : SamplingAt J) (hp : 0 < p) (hsp : 2 < s*p)
    (ha : 0 < A) (hE : Embeds H s A) (hN : 16 ≤ N)
    (hU : 1 ≤ U)
    (hw : ∑ i ∈ freqBox N, K.auxVariance Q β i ≤ W)
    (he : cost N δ U * ∑ i ∈ freqBox N, envelope K Q β i ≤ δ)
    (hm : ∀ σ : Config (Grid N), mag σ = m → atanh |spinMean σ| ≤ δ*U)
    (hM : ∀ σ : Config (Grid N), mag σ = m → |spinMean σ / δ| ≤ M)
    (hn : (1-t*l)^n * (4*Fintype.card (Grid N)) ≤ δ^2)
    (hf : (A/δ)^p * (n*(2*Fintype.card (Grid N)*exp (mgfCost*W-U))) ≤ 1) :
    ∑ σ, K.gibbs β m σ * ‖extendField H (-s) (fun x => K.field σ x / δ)‖^p ≤
      bound A M V s p J := by
  let G (z : Grid N → ℝ) :=
    2^p*((A*(2+M))^p + ‖extendField H (-s) (fun x => z x/δ)‖^p)
  have hG : avg K β t m n (fun _ z => G z) ≤ 2^p*((A*(2+M))^p+fieldCost s V p J) := by
    rw [show (fun (_ : Config (Grid N)) z => G z) = (fun _ z =>
      2^p*((A*(2+M))^p + ‖extendField H (-s) (fun x => z x/δ)‖^p)) from rfl,
      avg_mul,avg_add,hs.const]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (h.besov hs hd hQ hL H hV hv hJ hp hsp n)) (by positivity)
  have h0 : 0 < Q := by rw [hQ]; positivity
  have hx (σ : Config (Grid N)) :
      ‖extendField H (-s) (fun x => K.field σ x / δ)‖^p ≤ (A/δ)^p := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← mul_one_div]
    exact hE N hN _ _ (by positivity) (fun x => by
      rw [abs_div,abs_of_pos hd]; exact div_le_div_of_nonneg_right (K.field_bound σ x) hd.le)
  have hm' : 0 ≤ M := by
    by_contra! hu
    have hz : ∑ σ, K.gibbs β m σ = 0 := by
      apply sum_eq_zero
      intro σ _
      have hn' : mag σ ≠ m := fun he' => hu.not_ge ((abs_nonneg _).trans (hM σ he'))
      simp [Kac.gibbs,Kac.weight,hn']
    linarith [hs.mass]
  apply (hs.terminal h h0 hd hU he hm (h.tail hs hd hQ hL hw U) hn hx
    (by positivity) (fun z => by unfold G; positivity) hG
    (fun σ _ hσ ht => hE.comparison hN ha (hM σ hσ) ht p)).trans
  exact add_le_add le_rfl hf

end Gap
end Kawasaki.Refresh
