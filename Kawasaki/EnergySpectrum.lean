import Kawasaki.EnergyCoordinates

/-! Characterization of the full real affine Sobolev space by the coordinate model. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {u v : Spectrum} {x y : Phase} {i : RealMode} {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}

theorem sum_even {g : Frequency → ℝ} (he : ∀ k, g (-k) = g k)
    (hs : Summable (fun k : HalfWave => g k.val)) : Summable g := by
  let f := {k : Frequency | PositiveFreq k}.indicator g
  have h : Summable f := summable_subtype_iff_indicator.mp hs
  apply (h.add (h.comp_injective (@neg_injective Frequency _))).congr_cofinite
  filter_upwards [show ∀ᶠ k : Frequency in cofinite, k ≠ 0 by
    simp [Filter.eventually_cofinite]] with k hk
  simp only [Function.comp_apply]
  rcases frequency_cases k with h0|hp|hp
  · exact (hk h0).elim
  · simp [f,hp,neg_half ⟨_,hp⟩]
  · have hn := neg_half ⟨_,hp⟩
    simp only [neg_neg] at hn
    simp [f,hp,hn,he]

theorem pair_norm (v : RealMode → ℝ) (k : HalfWave) :
    ‖pairValue v k‖^2 = (v (k,false)^2 + v (k,true)^2) / 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [pairValue,Complex.mul_re,Complex.mul_im,← sq,div_pow]
  ring

theorem sob_pair (M : ℝ) (x : Phase) (k : HalfWave) :
    sobTerm (-1) (spectrum M x) k.val ≤ x (k,false)^2 + x (k,true)^2 := by
  have h := rate_pos (k,false)
  change 0 < omega k.val at h
  rw [sobTerm,spectrum,assemble_pos,pair_norm,Real.rpow_neg_one,inv_mul_le_iff₀ (by positivity)]
  simp only [amplitudes,rate,mul_pow,sq_sqrt h.le]
  nlinarith [mul_nonneg h.le (sq_nonneg (x (k,false))),mul_nonneg h.le (sq_nonneg (x (k,true)))]

theorem spectrum_sob (M : ℝ) (x : Phase) : Summable (sobTerm (-1) (spectrum M x)) := by
  have hf (b : Bool) : Summable (fun k : HalfWave => x (k,b)^2) :=
    (phase_square x).summable.comp_injective (fun _ _ h => congrArg Prod.fst h)
  apply sum_even _ ((hf false).add (hf true) |>.of_nonneg_of_le
    (fun k => sobTerm_nonneg _ _ _) (sob_pair M x))
  intro k
  simp only [sobTerm,spectrum_real M x k,Complex.norm_conj,omega_len,freqLen_neg]

theorem range_spectrum (M : ℝ) : range (spectrum M) =
    {u | Summable (sobTerm (-1) u) ∧ RealSpectrum u ∧ u 0 = (M : ℂ)} := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨spectrum_sob M x,spectrum_real M x,spectrum_mean M x⟩
  · rintro ⟨hs,hr,hm⟩
    exact ⟨_,spectrum_state hs hr hm⟩

end Kawasaki.Energy

