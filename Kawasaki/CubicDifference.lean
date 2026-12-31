import Kawasaki.LittleProduct
import Kawasaki.MixedWeights
import Kawasaki.WickField

/-! Cubic differences for two fields driven by the same noise.
The constants in the two Wick polynomials are identical. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}

variable {f g : C(Torus,ℂ)}

theorem fourier_add (f g : C(Torus,ℂ)) : fourierT (f+g) = fourierT f + fourierT g := by
  funext k
  simp only [fourierT,ContinuousMap.add_apply,add_mul,Pi.add_apply]
  exact integral_add (fourier_integrable _ _) (fourier_integrable _ _)

theorem hermite_diff (f g : C(Torus,ℂ)) (c : ℝ) :
    hermiteT 3 f c - hermiteT 3 g c =
      (f-g)*(hermiteT 2 f c + hermiteT 2 g c + hermiteT 2 g c + (f-g)*g) := by
  ext v
  simp only [hermiteT,ContinuousMap.sub_apply,ContinuousMap.add_apply,
    ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
  push_cast
  ring

theorem h2_smooth (hf : SmoothT f) (c : ℝ) : SmoothT (hermiteT 2 f c) := by
  simp only [SmoothT,hermiteT,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
  exact (ContDiff.mul hf hf).sub contDiff_const

theorem smooth_prod (h : Cutoff ρ) (r : ProductRule s t C)
    (hf : SmoothT f) (hg : SmoothT g)
    (hu : BesovBound ρ s (fourierT f) A) (hv : BesovBound ρ t (fourierT g) B) :
    BesovBound ρ t (fourierT (f*g)) (2*h.smoothC*C*A*B) := by
  rw [← h.product_smooth hf hg]
  exact r.torus h hu hv

theorem cubic_diff (h : Cutoff ρ) (r : ProductRule s t C)
    (hf : SmoothT f) (hg : SmoothT g)
    (hd : BesovBound ρ s (fourierT (f-g)) A)
    (hu : BesovBound ρ t (fourierT (hermiteT 2 f D)) B)
    (hv : BesovBound ρ t (fourierT (hermiteT 2 g D)) G)
    (hw : BesovBound ρ t (fourierT g) K) :
    BesovBound ρ t (fourierT (hermiteT 3 f D - hermiteT 3 g D))
      (2*h.smoothC*C*A*(B+G+G+2*h.smoothC*C*A*K)) := by
  have hd' : SmoothT (f-g) := ContDiff.sub hf hg
  have hu' := h2_smooth hf D
  have hv' := h2_smooth hg D
  have hh : SmoothT (hermiteT 2 f D + hermiteT 2 g D + hermiteT 2 g D + (f-g)*g) :=
    ContDiff.add (ContDiff.add (ContDiff.add hu' hv') hv') (hd'.mul hg)
  rw [hermite_diff]
  apply smooth_prod h r hd' hh hd
  rw [fourier_add,fourier_add,fourier_add]
  exact ((hu.add hv).add hv).add (smooth_prod h r hd' hg hd hw)

end Kawasaki.Comparison

