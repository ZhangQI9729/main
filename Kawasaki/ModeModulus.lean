import Kawasaki.TestBounds
import Kawasaki.DriftTests

/-! Apply the ordinary modulus estimate to all fixed real polynomial
tests, then to both components of each Fourier coefficient. -/
open MeasureTheory Filter Finset Real
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {E : Type} [PseudoMetricSpace E] {Y Z : ∀ n, ℝ → Ω n → E} {T : ℝ}

theorem Modulus.congr (hy : Modulus μ Y T) (he : ∀ᶠ n in atTop, Y n = Z n) : Modulus μ Z T := by
  intro r hr η hη
  obtain ⟨h,hh,hu⟩ := hy r hr η hη
  refine ⟨h,hh,?_⟩
  filter_upwards [hu,he] with n hn he'
  rwa [← he']

variable [∀ n, IsProbabilityMeasure (μ n)]

theorem Modulus.complex {Y : ∀ n, ℝ → Ω n → ℂ}
    (hr : Modulus μ (fun n t w => (Y n t w).re) T)
    (hi : Modulus μ (fun n t w => (Y n t w).im) T) : Modulus μ Y T := by
  intro r hr' η hη
  obtain ⟨u,hu,hu'⟩ := hr _ (half_pos hr') _ (half_pos hη)
  obtain ⟨v,hv,hv'⟩ := hi _ (half_pos hr') _ (half_pos hη)
  refine ⟨min u v,lt_min hu hv,?_⟩
  filter_upwards [hu',hv'] with n hn hm
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add hn hm).trans_eq (add_halves η)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨t,ht,s,hs,hd,he⟩
  rw [dist_eq_norm] at he
  have h1 := he.trans_le (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re,Complex.sub_im] at h1
  by_cases hh : r/2 < |(Y n t w).re - (Y n s w).re|
  · exact .inl ⟨t,ht,s,hs,hd.trans (min_le_left _ _),by rwa [Real.dist_eq]⟩
  exact .inr ⟨t,ht,s,hs,hd.trans (min_le_right _ _),by rw [Real.dist_eq]; linarith⟩

namespace Equilibrium
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {a d b : ℝ} {ha : 0 < a}
    {β : ℕ → ℝ} {m : ℕ → ℤ} {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    (h : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hb : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant) (hT : 0 ≤ T)
include h hn hd hb hk hT

theorem test_modulus (S : Finset Frequency) (z : Spectrum) :
    Modulus μ (fun n t w => (K n).observable d b S z (X n t w)) T := by
  obtain ⟨L,hL,hg⟩ := test_bounds S z
  apply modulus_of_osc (V := testVariance a d L) (testJump_limit hn hb d L)
  intro r g hr hg' hg1
  filter_upwards [hk] with n hn'
  exact Kac.heat_osc (h n).chain hT hg' hg1 hr (by unfold testVariance; positivity)
    (testJump_nonneg hd hL.le b _) ((K n).poly_bounds (β n) (m n) ha hn' b S z (hg _).1 hd)

theorem mode_modulus {ρ : Plane → ℝ} (H : Cutoff ρ) (s : ℝ) (k : Frequency) :
    Modulus μ (fun n t w => coeff H s (extendField H s ((K n).gridX d b (X n t w))) k) T := by
  have he (c : ℂ) : Modulus μ (fun n t w =>
      (c * coeff H s (extendField H s ((K n).gridX d b (X n t w))) k).re) T := by
    apply (test_modulus h hn hd hb hk hT {-k} (fun _ => c)).congr
    filter_upwards [box_eventually hn {-k}] with n hh
    funext t w
    rw [extendField_fourier]
    change gridPair (mesh (size n)) ((K n).gridX d b (X n t w)) (gridPoly _ {-k} (fun _ => c)) = _
    rw [← polyPair_grid _ hh]
    simp [polyPair]
  apply Modulus.complex
  · simpa using he 1
  · simpa [Complex.mul_re] using he (-Complex.I)

end Equilibrium
end Kawasaki
