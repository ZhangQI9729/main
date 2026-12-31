import Kawasaki.ModeConvolution

/-! Reality of the Wick powers follows from convergence of the
cutoffs, independently of any chosen measurable version. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {x y u₁ u₂ v₁ v₂ : ℝ → Rough H} {T M : ℝ} {φ : ℕ → ℕ}

open scoped ComplexConjugate

theorem real_closed : IsClosed {u : Spectrum | RealSpectrum u} := by
  simp only [RealSpectrum,Set.setOf_forall]
  exact isClosed_iInter fun k => isClosed_eq (continuous_apply (-k))
    (Complex.continuous_conj.comp (continuous_apply k))

theorem wick_real (h : Cutoff ρ) (hu : RealSpectrum u) (D : ℝ) (m J : ℕ) :
    RealSpectrum (wickApprox ρ D m J u) := by
  have he (v : Torus) :
      conj (cutoffWick ρ m J (smoothVariance ρ D J) u v) =
        cutoffWick ρ m J (smoothVariance ρ D J) u v := by
    have hr : ((lowPass ρ J u v).re:ℂ) = lowPass ρ J u v := (hu.cut h _).real _ _
    rw [cutoffWick,← hermiteT_real hr,Complex.conj_ofReal]
  intro k
  simp only [wickApprox,fourierT,← integral_conj,charT_neg,map_mul,he,starRingEnd_self_apply]

theorem AtPoint.real {x u v : Rough H}
    (h : AtPoint H D φ (lower H x) u v) (hx : RealSpectrum (coeff H roughOrder x)) :
    RealSpectrum (coeff H roughOrder v) := by
  have hm : RealSpectrum (coeff H (-1) (lower H x)) := by rw [lower_coeff]; exact hx
  apply real_closed.mem_of_tendsto ((continuous_pi (coeff_cont H roughOrder)).continuousAt.tendsto.comp h.2)
  filter_upwards with n
  change RealSpectrum (coeff H roughOrder
    (wickField H (-1) roughOrder D 3 (φ n) (lower H x)))
  rw [wickField_coeff]
  exact wick_real H hm _ _ _

def body (χ A : ℝ) (x v : Rough H) (k : Frequency) :=
  (χ:ℂ)*coeff H roughOrder v k - (A:ℂ)*coeff H roughOrder x k

def source (χ A : ℝ) (x y v₁ v₂ : ℝ → Rough H) (t : ℝ) :=
  body χ A (x t) (v₁ t) - body χ A (y t) (v₂ t)

theorem real_sub (hu : RealSpectrum u) (hv : RealSpectrum v) : RealSpectrum (u-v) := by
  intro k; rw [Pi.sub_apply,Pi.sub_apply,hu,hv,map_sub]

theorem real_body {x v : Rough H}
    (hx : RealSpectrum (coeff H roughOrder x)) (hv : RealSpectrum (coeff H roughOrder v))
    (χ A : ℝ) : RealSpectrum (body χ A x v) := by
  intro k
  rw [body,body,hx,hv,map_sub,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]

theorem source_real (h : Regular T D φ x u₁ v₁) (h' : Regular T D φ y u₂ v₂)
    (ht : t ≤ T) (hx : ∀ r ∈ Icc 0 t, RealSpectrum (coeff H roughOrder (x r)))
    (hy : ∀ r ∈ Icc 0 t, RealSpectrum (coeff H roughOrder (y r))) (χ A : ℝ) :
    ∀ᵐ r ∂timeLaw t, RealSpectrum (source χ A x y v₁ v₂ r) := by
  have hu : timeLaw t ≤ timeLaw T := Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl
  filter_upwards [h.point.filter_mono (ae_mono hu),h'.point.filter_mono (ae_mono hu),
    ae_restrict_mem measurableSet_Ioc] with r hr hr' hs
  have he := hx r (Ioc_subset_Icc_self hs)
  have he' := hy r (Ioc_subset_Icc_self hs)
  exact real_sub (real_body he (hr.real he) _ _) (real_body he' (hr'.real he') _ _)

end Kawasaki.Comparison

