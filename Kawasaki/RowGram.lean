import Kawasaki.GramSymbol

/-! Equation (gram): the control measure gives the cross covariance, including the constant 4 C_Υ. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}
open scoped ComplexConjugate
variable {q J : ℝ} {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {x y : Grid N}
    {U V : Grid N → Grid N → ℝ}
variable (k : Scale K β θ Q δ m c B)
include k

theorem Scale.site_lp_two (u : Grid N → ℝ) (T : ℝ) :
    MemLp (siteJump K Q θ δ u T) 2 (upsilon N Q T) :=
  (memLp_two_iff_integrable_sq
    (site_jump_measurable k.invariant _ _ _ _ _).aestronglyMeasurable).mpr
      (k.site_square u T).1

theorem Scale.site_covariance (u : Grid N → ℝ) (T : ℝ) :
    (∫ z, siteJump K Q θ δ u T z ^ 2 ∂upsilon N Q T) = 4/auxFloor*covariance K Q θ u := by
  rw [(k.site_square u T).2,prediction_end k.invariant k.stable]

theorem Scale.gram_cov (hU : MultRow U ψ) (hV : MultRow V φ) (T : ℝ) (x y : Grid N) :
    (∫ z, siteJump K Q θ δ (U x) T z * siteJump K Q θ δ (V y) T z ∂upsilon N Q T) =
      4/auxFloor * Chaos.cov (weights N (K.auxVariance Q θ))
        (Chaos.basis N ψ x) (Chaos.basis N φ y) := by
  let f := siteJump K Q θ δ (U x) T
  let g := siteJump K Q θ δ (V y) T
  let ν := upsilon N Q T
  have hv := (k.site_square (U x) T).1
  have hw := (k.site_square (V y) T).1
  have hi : Integrable (fun z => 2*(f z*g z)) ν :=
    ((k.site_lp_two _ _).integrable_mul (k.site_lp_two _ _)).const_mul _
  have he : (∫ z, (f z+g z)^2 ∂ν) =
      (∫ z, f z^2 ∂ν) + (∫ z, g z^2 ∂ν) + 2*(∫ z, f z*g z ∂ν) := by
    have hu : Integrable (fun z => f z^2 + g z^2) ν := hv.add hw
    rw [← integral_add hv hw,← integral_const_mul,← integral_add hu hi]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp [f,g]; ring
  have hx := k.site_covariance (U x+V y) T
  rw [site_jump_add,cross_cov hU hV] at hx
  change (∫ z, (f z+g z)^2 ∂ν) = _ at hx
  rw [he] at hx
  unfold f g ν at hx
  rw [k.site_covariance,k.site_covariance] at hx
  linarith

theorem Scale.gram (hU : MultRow U ψ) (hV : MultRow V φ) (T : ℝ) (x y : Grid N) :
    Complex.ofReal (∫ z, siteJump K Q θ δ (U x) T z * siteJump K Q θ δ (V y) T z ∂upsilon N Q T) =
      (4/auxFloor : ℝ) * symbol (Chaos.spectrum N (K.auxVariance Q θ) ψ φ) (x-y) := by
  rw [k.gram_cov hU hV,Complex.ofReal_mul,
    basis_link hU.1 hV.1 (variance_even K Q θ) (by simp [Kac.auxVariance]) N x y]

end Kawasaki.Auxiliary

