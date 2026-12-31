import Kawasaki.LittleProduct
import Kawasaki.Neighbours
import Kawasaki.TorusPowers

/-! The real subspace in the Fourier model and preservation by the
trigonometric extension and radial cutoff. -/
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ} {u : Spectrum} {ρ : Plane → ℝ}

def RealSpectrum (u : Spectrum) := ∀ k, u (-k) = conj (u k)

theorem dft_conj (f : Grid N → ℝ) (k : Grid N) :
    dft (fun x => (f x : ℂ)) (-k) = conj (dft (fun x => (f x : ℂ)) k) := by
  simp only [dft,rawFT,mode_neg_left,map_div₀,map_sum,map_mul,Complex.conj_ofReal,map_natCast]

theorem extension_real (f : Grid N → ℝ) :
    RealSpectrum (fourierT (extension (fun x => (f x : ℂ)))) := by
  intro k
  simp only [extension_coeff,mem_freqBox,InBox,Prod.fst_neg,Prod.snd_neg,Int.natAbs_neg,
    index_neg,dft_conj,apply_ite (conj : ℂ → ℂ),map_zero]

theorem RealSpectrum.real (hu : RealSpectrum u) (v : Torus) (N : ℕ) :
    ((trigSum (freqBox N) u v).re : ℂ) = trigSum (freqBox N) u v := by
  have he : conj (trigSum (freqBox N) u v) = trigSum (freqBox N) u v := by
    rw [trigSum_eval,← sum_centered N,map_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.neg (Grid N))]
    simp only [Equiv.neg_apply,centered_neg,hu _,charT_neg,map_mul]
  exact Complex.conj_eq_iff_re.mp he

theorem RealSpectrum.cut (hu : RealSpectrum u) (h : Cutoff ρ) (J : ℝ) :
    RealSpectrum (cutSpectrum ρ J u) := by
  intro k
  rw [cutSpectrum,cutSpectrum,h.cut_neg,hu k,map_mul,Complex.conj_ofReal]

def gridCut (ρ : Plane → ℝ) (J : ℝ) (f : Grid N → ℝ) (x : Grid N) :=
  (gridOp (cutSymbol ρ J) (fun y => (f y : ℂ)) x).re

theorem Cutoff.ext_cut (h : Cutoff ρ) {J : ℝ} (hJ : 0 < J) (f : Grid N → ℂ) :
    extension (gridOp (cutSymbol ρ J) f) = lowPass ρ J (fourierT (extension f)) := by
  apply fourierT_injective
  rw [lowPass,fourierT_trig (h.cut_covers hJ _)]
  funext k
  exact gridOp_ext_coeff _ _ _

theorem Cutoff.gridCut_eq (h : Cutoff ρ) {J : ℝ} (hJ : 0 < J) (f : Grid N → ℝ) (x : Grid N) :
    (gridCut ρ J f x : ℂ) =
      lowPass ρ J (fourierT (extension (fun y => (f y : ℂ)))) (gridPoint x) := by
  have he := congrArg (fun g : C(Torus,ℂ) => g (gridPoint x))
    (h.ext_cut hJ (fun y => (f y : ℂ)))
  dsimp only at he
  rw [extension_restrict] at he
  rw [gridCut,he]
  exact ((extension_real f).cut h J).real _ _

end Kawasaki
