import Kawasaki.BandDissipation

/-! Derivative of the energy of a dyadic band along the finite
dimensional auxiliary response. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
open Refresh (hat hat_zero hat_add hat_scale hat_inv hat_sq hat_apply)
open scoped ComplexConjugate

def modeWork (x y : ℂ) := 2*(y*conj x).re

def bandSq (ρ : Plane → ℝ) (j : ℕ) (f : Grid N → ℝ) :=
  ∑ k ∈ freqBox N, gridBand ρ N j k ^ 2 * ‖hat f k‖^2

def bandWork (ρ : Plane → ℝ) (j : ℕ) (f g : Grid N → ℝ) :=
  ∑ k ∈ freqBox N, gridBand ρ N j k ^ 2 * modeWork (hat f k) (hat g k)

theorem bandSq_eq (ρ : Plane → ℝ) (j : ℕ) (f : Grid N → ℝ) :
    bandSq ρ j f = gridL2Sq (gridBlock ρ j (cx f)) :=
  (gridBlock_fourier ρ j (cx f)).symm

theorem bandSq_nonneg (ρ : Plane → ℝ) (j : ℕ) (f : Grid N → ℝ) :
    0 ≤ bandSq ρ j f := sum_nonneg fun _ _ => by positivity

theorem hat_smooth (N : ℕ) (k : Frequency) : ContDiff ℝ 1 (fun f : Grid N → ℝ => hat f k) := by
  unfold hat dft rawFT
  simp only [div_eq_mul_inv]
  apply ContDiff.mul _ contDiff_const
  apply ContDiff.sum
  intro i _
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)).mul contDiff_const

theorem bandSq_smooth (ρ : Plane → ℝ) (j N : ℕ) : ContDiff ℝ 1 (bandSq (N := N) ρ j) := by
  unfold bandSq
  apply ContDiff.sum
  intro i _
  simp_rw [Complex.sq_norm]
  simp only [Complex.normSq_apply]
  have hu := Complex.reCLM.contDiff.comp (hat_smooth N i)
  have hv := Complex.imCLM.contDiff.comp (hat_smooth N i)
  exact contDiff_const.mul ((hu.mul hu).add (hv.mul hv))

theorem bandWork_cont (ρ : Plane → ℝ) (j N : ℕ) :
    Continuous (fun w : (Grid N → ℝ) × (Grid N → ℝ) => bandWork ρ j w.1 w.2) := by
  unfold bandWork modeWork
  apply continuous_finset_sum
  intro i _
  have he := (hat_smooth N i).continuous
  exact continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp
    ((he.comp continuous_snd).mul (continuous_star.comp (he.comp continuous_fst)))))

theorem mode_deriv (x y : ℂ) :
    HasDerivAt (fun t : ℝ => ‖x+(t:ℂ)*y‖^2) (modeWork x y) 0 := by
  have he : (fun t : ℝ => ‖x+(t:ℂ)*y‖^2) =
      (fun t : ℝ => (x.re+t*y.re)^2+(x.im+t*y.im)^2) := by
    funext t
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [sq]
  rw [he]
  convert ((((hasDerivAt_id' (0:ℝ)).mul_const y.re).const_add x.re).pow 2).add
    ((((hasDerivAt_id' (0:ℝ)).mul_const y.im).const_add x.im).pow 2) using 1
  simp [modeWork,Complex.mul_re]
  ring

theorem hat_direction (f g : Grid N → ℝ) (t : ℝ) (k : Frequency) :
    hat (direction f g t) k = hat f k + (t:ℂ) * hat g k := by
  change hat (fun i => f i + t*g i) k = _
  rw [hat_add,hat_scale]

theorem band_deriv (ρ : Plane → ℝ) (j : ℕ) (f g : Grid N → ℝ) :
    HasDerivAt (fun t => bandSq ρ j (direction f g t)) (bandWork ρ j f g) 0 := by
  simp only [bandSq,bandWork,hat_direction]
  exact HasDerivAt.fun_sum fun i _ => (mode_deriv _ _).const_mul _

end Kawasaki.Auxiliary
