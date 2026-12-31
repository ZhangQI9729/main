import Kawasaki.WickBinomial
import Kawasaki.FreeProjection

/-! A regular factor can multiply a negative-order distribution repeatedly. On smooth inputs this agrees with the classical product. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}

def regularProduct (r : ProductRule γ s C) (H : Cutoff ρ) (v : Little H γ)
    (w : Little H s) : ℕ → Little H s
  | 0 => w
  | j+1 => r.multiply H v (regularProduct r H v w j)

theorem product_cont (r : ProductRule γ s C) (H : Cutoff ρ) (j : ℕ) :
    Continuous (fun x : Little H γ × Little H s => regularProduct r H x.1 x.2 j) := by
  induction j with
  | zero => exact continuous_snd
  | succ j ih =>
    simpa only [regularProduct,Function.comp_def] using
      (r.multiply_continuous H).comp (continuous_fst.prodMk ih)

theorem smooth_mul_power (hf : SmoothT f) (hg : SmoothT g) (j : ℕ) :
    SmoothT (f^j*g) := by
  induction j with
  | zero => simpa
  | succ j ih => simpa only [pow_succ',mul_assoc] using hf.mul ih

theorem product_smooth (r : ProductRule γ s C) {v : Little H γ} {w : Little H s}
    (hf : SmoothT f) (hg : SmoothT g) (hv : coeff H γ v = fourierT f)
    (hw : coeff H s w = fourierT g) (j : ℕ) :
    coeff H s (regularProduct r H v w j) = fourierT (f^j*g) := by
  induction j with
  | zero => simpa only [regularProduct,pow_zero,one_mul]
  | succ j ih =>
    rw [regularProduct,r.multiply_coeff,hv,ih,H.product_smooth hf (smooth_mul_power hf hg _),
      pow_succ',mul_assoc]

def translate (r : ProductRule γ s C) (H : Cutoff ρ) (m : ℕ)
    (v : Little H γ) (w : ℕ → Little H s) :=
  ∑ i ∈ range (m+1), m.choose i • regularProduct r H v (w i) (m-i)

theorem coeff_additive (H : Cutoff ρ) (s : ℝ) : ∃ L : Little H s →+ Spectrum, ⇑L = coeff H s := by
  refine ⟨⟨⟨coeff H s,coeff_zero H s⟩,?_⟩,rfl⟩
  intro v w
  change coeff H s (v+w) = coeff H s v + coeff H s w
  rw [← sub_eq_iff_eq_add,← coeff_sub,add_sub_cancel_right]

def transform : C(Torus,ℂ) →+ Spectrum where
  toFun := fourierT
  map_zero' := by ext k; simp [fourierT]
  map_add' := Comparison.fourier_add

end Wick

end Kawasaki

