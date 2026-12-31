import Kawasaki.CubicDifference

/-! Uniform estimates for differences of the actual smooth cutoffs.
Only the difference of the two fields needs positive regularity. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}

theorem pass_bound (h : Cutoff ρ) (hJ : 1 ≤ J) (hu : BesovBound ρ s u A) :
    BesovBound ρ s (fourierT (lowPass ρ J u)) (h.smoothC*A) := by
  have hp : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  rw [lowPass,fourierT_trig (h.cut_covers (by linarith : 0 < (J:ℝ)) _)]
  exact fun j => (h.blockSize_cut hp _ _ _).trans (mul_le_mul_of_nonneg_left (hu _) h.smoothC_pos.le)

theorem pass_sub (h : Cutoff ρ) (hJ : 1 ≤ J) (u v : Spectrum) :
    fourierT (lowPass ρ J u - lowPass ρ J v) = fourierT (lowPass ρ J (u-v)) := by
  have hp : 0 < (J:ℝ) := by exact_mod_cast hJ
  funext k
  simp only [fourierT_sub,lowPass,fourierT_trig (h.cut_covers hp _),
    cutSpectrum,Pi.sub_apply,mul_sub]

def prodCost (h : Cutoff ρ) (C : ℝ) := 2*h.smoothC*C*h.smoothC

theorem prodCost_pos (h : Cutoff ρ) (hC : 0 < C) : 0 < prodCost h C := by
  have := h.smoothC_pos
  unfold prodCost; positivity

variable {x y : Little H s}

theorem cubic_cut (r : ProductRule a t C) (hJ : 1 ≤ J) (D : ℝ)
    (hd : BesovBound ρ a (coeff H s x - coeff H s y) A)
    (hy : BesovBound ρ t (coeff H s y) K) :
    ‖wickField H s t D 3 J x - wickField H s t D 3 J y‖ ≤
      prodCost H C*A*(‖wickField H s t D 2 J x‖+‖wickField H s t D 2 J y‖+
        ‖wickField H s t D 2 J y‖+prodCost H C*A*(H.smoothC*K)) := by
  have hx₂ := little_bound H t (wickField H s t D 2 J x)
  have hy₂ := little_bound H t (wickField H s t D 2 J y)
  rw [wickField_coeff] at hx₂ hy₂
  have he := pass_bound H hJ hd
  rw [← pass_sub H hJ] at he
  have hf (u : Spectrum) : SmoothT (lowPass ρ J u) := trigSum_smooth _ _
  have hb := cubic_diff H r (D := smoothVariance ρ D J) (hf _) (hf _)
    he hx₂ hy₂ (pass_bound H hJ hy)
  apply little_of_bound
  rw [coeff_sub,wickField_coeff,wickField_coeff,wickApprox,wickApprox,cutoffWick,cutoffWick]
  rw [show ∀ f g : C(Torus,ℂ), fourierT f - fourierT g = fourierT (f-g)
    from fun f g => funext fun k => (fourierT_sub f g k).symm]
  unfold prodCost
  rw [mul_assoc (2*H.smoothC*C) H.smoothC A]
  exact hb

end Kawasaki.Comparison

