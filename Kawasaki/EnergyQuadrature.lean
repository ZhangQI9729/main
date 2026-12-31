import Kawasaki.EnergyFixedMean

/-! The discrete quartic equals the fourth moment on the continuous torus. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

theorem sampling_sq {F : C(Torus,ℂ)} (h : covers (freqBox N) (fourierT F)) :
    gridL2Sq (fun j : Grid N => F (gridPoint j)) = ∫ v, ‖F v‖^2 ∂haarTorus := by
  let f (j : Grid N) := F (gridPoint j)
  have he : extension f = F := grid_exact_reconstruct le_rfl h
  have hh : (∑ k ∈ freqBox N, ‖fourierT F k‖^2) = ∫ v, ‖F v‖^2 ∂haarTorus :=
    (hasSum_sum_of_ne_finset_zero (f := fun k => ‖fourierT F k‖^2) (fun k hk => by
      simp [h k hk])).unique (parseval_torus F)
  rw [gridL2_fourier,← hh]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← show dft f (index N k) = fourierT F k by
    rw [← he,extension_coeff,if_pos hk]]

def low (ρ : Plane → ℝ) (J : ℕ) (p : Phase) := lowPass ρ J (spectrum 0 p)

theorem low_covers (ρ : Plane → ℝ) (J : ℕ) (p : Phase) :
    covers (freqBox (2*J)) (fourierT (low ρ J p)) := by
  have he : ⌈2*(J:ℝ)⌉₊ = 2*J := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,Nat.ceil_natCast]
  intro k hk
  rw [low,lowPass,he,fourierT_sum,if_neg hk]

def slice (ρ : Plane → ℝ) (J : ℕ) (p : Phase) :=
  waves (2*J) (quadN J) (row ρ J (spectrum 0 p))

theorem slice_grid (H : Cutoff ρ) (hJ : 0 < J) (p : Phase) (j : Grid (quadN J)) :
    (slice ρ J p j : ℂ) = low ρ J p (gridPoint j) := by
  have hh := nodes_waves H hJ (spectrum_real 0 p) (spectrum_mean 0 p) _ j
  rw [zero_add] at hh
  rw [slice,← hh]
  exact ((spectrum_real 0 p).cut H J).real _ _

def fourthAt (ρ : Plane → ℝ) (J : ℕ) (p : Phase) :=
  two (slice ρ J p * slice ρ J p)^2

theorem fourth_eq (H : Cutoff ρ) (hJ : 0 < J) (p : Phase) :
    fourthAt ρ J p = ∫ v, ‖low ρ J p v‖^4 ∂haarTorus := by
  have hs : covers (freqBox (quadN J)) (fourierT (low ρ J p ^ 2)) := by
    intro k hk
    exact ((low_covers ρ J p).pow 2) k
      (fun h => hk (freqBox_mono (by unfold quadN; omega) h))
  have he := sampling_sq hs
  simp only [ContinuousMap.pow_apply,norm_pow,← pow_mul] at he
  rw [fourthAt,two,second_sq,← he]
  congr 1
  ext1 j
  simp only [cx,Pi.mul_apply,Complex.ofReal_mul,slice_grid H hJ,sq]

end Kawasaki.Energy

