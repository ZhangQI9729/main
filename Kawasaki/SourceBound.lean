import Kawasaki.RealForcing

/-! The actual combined source in the difference equation has the
required block bounds and integrable Fourier coefficients. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {x y u₁ u₂ v₁ v₂ : ℝ → Rough H} {T M : ℝ} {φ : ℕ → ℕ}

theorem scale_bound (h : BesovBound ρ s u B) (a : ℝ) :
    BesovBound ρ s (fun k => (a:ℂ)*u k) (|a| * B) := by
  intro j
  have he : block ρ j (fun k => (a:ℂ)*u k) = (a:ℂ) • block ρ j u := by
    apply ContinuousMap.ext
    intro x
    simp only [block,trigSum_eval,ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [blockSize,he,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem source_bound (χ A : ℝ) (x y v₁ v₂ : ℝ → Rough H) (r : ℝ) :
    BesovBound ρ roughOrder (source χ A x y v₁ v₂ r) (forcing χ A x y v₁ v₂ r) := by
  have hv := scale_bound (little_bound H roughOrder (v₁ r-v₂ r)) χ
  have hx := scale_bound (little_bound H roughOrder (x r-y r)) A
  have he := hv.sub hx
  convert he using 1
  funext k
  simp only [source,Pi.sub_apply,body,coeff_sub]
  ring

theorem coeff_int (hx : MemLp x 8 (timeLaw T)) (k : Frequency) :
    Integrable (fun r => coeff H roughOrder (x r) k) (timeLaw T) := by
  refine ((hx.integrable (by norm_num)).norm.const_mul (coefficientCost roughOrder k)).mono'
    ((coeff_cont H _ k).comp_aestronglyMeasurable hx.aestronglyMeasurable) ?_
  exact ae_of_all _ fun r => coeff_norm _ _ _ _

theorem body_int (h : Regular T D φ x u₁ v₁) (χ A : ℝ) (k : Frequency) :
    Integrable (fun r => body χ A (x r) (v₁ r) k) (timeLaw T) :=
  ((coeff_int h.cube k).const_mul (χ:ℂ)).sub ((coeff_int h.field k).const_mul (A:ℂ))

theorem source_int (h : Regular T D φ x u₁ v₁) (h' : Regular T D φ y u₂ v₂)
    (ht : t ≤ T) (χ A : ℝ) (k : Frequency) :
    Integrable (fun r => source χ A x y v₁ v₂ r k) (timeLaw t) :=
  ((body_int h χ A k).sub (body_int h' χ A k)).mono_measure
    (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl)

end Kawasaki.Comparison

