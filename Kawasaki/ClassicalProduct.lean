import Kawasaki.TorusProduct

/-! Identification with ordinary multiplication whenever both input
block series are absolutely convergent in the uniform norm. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {s A : ℝ} {u w : Spectrum} {f g : C(Torus,ℂ)}

theorem fourierT_hasSum {I : Type*} {F : I → C(Torus,ℂ)}
    (hF : HasSum F f) (k : Frequency) :
    HasSum (fun i => fourierT (F i) k) (fourierT f k) :=
  hF.map (AddMonoidHom.ofMapSub (fun g => fourierT g k) (fun a b => fourierT_sub a b k))
    (fourierT_cont k)

theorem BesovBound.block_summable (hu : BesovBound ρ s u A) (hs : 0 < s) :
    Summable (fun j => ‖block ρ j u‖) :=
  ((weight_summable (neg_neg_of_pos hs)).mul_right A).of_nonneg_of_le
    (fun _ => norm_nonneg _) hu.block_le

theorem Cutoff.coeff_of_sum (h : Cutoff ρ) (hf : HasSum (fun j => block ρ j u) f) :
    fourierT f = u := by
  funext k
  have ht := fourierT_hasSum hf k
  simp only [h.block_coeff] at ht
  simpa only [Complex.ofReal_one,one_mul] using
    ht.unique ((Complex.hasSum_ofReal.mpr (h.band_sum_one k)).mul_right (u k))

theorem Cutoff.block_series (h : Cutoff ρ) (hf : Summable (fun j => ‖block ρ j (fourierT f)‖)) :
    HasSum (fun j => block ρ j (fourierT f)) f := by
  have ht := (Summable.of_norm hf).hasSum
  rw [fourierT_injective (h.coeff_of_sum ht)] at ht
  exact ht

theorem Cutoff.of_positive (h : Cutoff ρ) (hs : 0 < s) (hu : BesovBound ρ s u A) :
    ∃ f : C(Torus,ℂ), fourierT f = u ∧ ‖f‖ ≤ (∑' j, dyadicWeight (-s) j)*A := by
  have ht := hu.block_summable hs
  refine ⟨_,h.coeff_of_sum (Summable.of_norm ht).hasSum,?_⟩
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hu.block_le
    ((weight_summable (neg_neg_of_pos hs)).mul_right A))

theorem absolute_product {X : Type*} [NormedRing X] [CompleteSpace X]
    {F G : ℕ → X} {a b : X} (hF : HasSum F a) (hG : HasSum G b)
    (hf : Summable (fun i => ‖F i‖)) (hg : Summable (fun j => ‖G j‖)) :
    HasSum (fun p : ℕ × ℕ => F p.1 * G p.2) (a*b) :=
  hF.mul hG (summable_mul_of_summable_norm hf hg)

theorem product_fourier_series {F G : ℕ → C(Torus,ℂ)} (hF : HasSum F f) (hG : HasSum G g)
    (hf : Summable (fun i => ‖F i‖)) (hg : Summable (fun j => ‖G j‖)) (k : Frequency) :
    (∑' p : ℕ × ℕ, fourierT (F p.1 * G p.2) k) = fourierT (f*g) k :=
  (fourierT_hasSum (absolute_product hF hG hf hg) k).tsum_eq

theorem Cutoff.product_classical (h : Cutoff ρ)
    (hf : Summable (fun j => ‖block ρ j (fourierT f)‖))
    (hg : Summable (fun j => ‖block ρ j (fourierT g)‖)) :
    productCoeff ρ (fourierT f) (fourierT g) = fourierT (f*g) := by
  funext k
  unfold productCoeff blockProduct
  exact product_fourier_series (h.block_series hf) (h.block_series hg) hf hg k

theorem Cutoff.product_smooth (h : Cutoff ρ) (hf : SmoothT f) (hg : SmoothT g) :
    productCoeff ρ (fourierT f) (fourierT g) = fourierT (f*g) := by
  apply h.product_classical
  · exact (hf.rapid.besov h 1).block_summable zero_lt_one
  · exact (hg.rapid.besov h 1).block_summable zero_lt_one

end Kawasaki
