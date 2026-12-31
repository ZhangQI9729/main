import Kawasaki.CurrentLimit

/-! §6, l:drift-expansion. The summation by parts is carried out before
removing the self correction q σ inside the cube. -/
open Finset Real
noncomputable section
namespace Kawasaki

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem grid_difference (v : Fin 2 → G) {ε : ℝ} (hε : ε ≠ 0) (f g : G → ℝ) :
    (∑ a, ∑ x, grad ε (v a) g x * (f x - f (x+v a))) =
      gridPair ε f (lap ε v g) / ε := by
  have he := grid_sbp ε v f g
  rw [neg_eq_iff_eq_neg.mp he]
  simp only [gridPair, neg_div, sum_div, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  unfold grad
  field_simp
  ring

def cubicScale (ε α δ : ℝ) := ε^2 * δ^2 / (6*α)

namespace Kac
variable (k : Kac G) (β q : ℝ) (v : Fin 2 → G) (ε α δ : ℝ)

def rescaled (δ : ℝ) (σ : Config G) (x : G) := k.field σ x / δ
def fieldPlus (q : ℝ) (σ : Config G) (x : G) := k.field σ x + q * spin σ x

def drift0 (φ : G → ℝ) (σ : Config G) :=
  ε^2 / (2*α) * (1-β*q) * gridPair ε (k.rescaled δ σ)
    (fun x => lap ε v φ x - β * k.apply (lap ε v φ) x) +
  β^3 * cubicScale ε α δ * gridPair ε (fun x => (k.rescaled δ σ x)^3)
    (k.apply (lap ε v φ))

def cubeCorrection (φ : G → ℝ) (σ : Config G) :=
  ε^2 * β^3 / (6*α*δ) * gridPair ε
    (fun x => (k.fieldPlus q σ x)^3 - (k.field σ x)^3) (k.apply (lap ε v φ))

omit [AddCommGroup G] in
theorem linear_pair (hδ : δ ≠ 0) (ψ : G → ℝ) (σ : Config G) :
    gridPair ε (fun x => spin σ x - β*k.field σ x) (k.apply ψ) =
      δ * gridPair ε (k.rescaled δ σ) (fun x => ψ x - β*k.apply ψ x) := by
  have he : (∑ i, spin σ i * k.apply ψ i) = ∑ i, k.field σ i * ψ i := by
    rw [k.apply_symm (spin σ)]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [gridPair, sub_mul, sum_sub_distrib, he, rescaled, mul_sub]
  simp only [mul_left_comm δ (ε^2), mul_sum]
  congr 1 <;> (refine sum_congr rfl fun x _ => ?_; field_simp)

omit [AddCommGroup G] in
theorem cube_pair (hδ : δ ≠ 0) (ψ : G → ℝ) (σ : Config G) :
    gridPair ε (fun x => (k.fieldPlus q σ x)^3) ψ =
      δ^3 * gridPair ε (fun x => (k.rescaled δ σ x)^3) ψ +
        gridPair ε (fun x => (k.fieldPlus q σ x)^3 - (k.field σ x)^3) ψ := by
  unfold gridPair rescaled
  rw [mul_left_comm (δ^3), ← mul_add]
  congr 1
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  field_simp
  ring

variable [DecidableEq G]

def driftTransport (φ : G → ℝ) (a : Fin 2) (σ : Config G) :=
  ε^3 / (α*δ) * ∑ x, grad ε (v a) (k.apply φ) x * k.currentErr β true x (x+v a) σ

theorem drift_split (hε : ε ≠ 0) (hδ : δ ≠ 0) (hα : α ≠ 0)
    (hk : k.TranslationInvariant) (hq : ∀ x a, k.K x (x+v a) = q)
    (φ : G → ℝ) :
    k.generator β (bonds v) α (k.fieldTest ε δ φ) - k.drift0 β q v ε α δ φ =
      (1/2:ℝ) • (∑ a, k.driftTransport β v ε α δ φ a) +
        k.cubeCorrection β q v ε α δ φ := by
  ext σ
  let w := fun a x => grad ε (v a) (k.apply φ) x
  let J := fun a x => k.current β σ x (x+v a)
  let L := fun x => spin σ x - β*k.field σ x
  let P := fun x => (k.fieldPlus q σ x)^3
  have he : ∑ a, ∑ x, w a x * k.currentErr β true x (x+v a) σ =
      2 * (∑ a, ∑ x, J a x * w a x) -
        (1-β*q) * (∑ a, ∑ x, w a x * (L x-L (x+v a))) -
        β^3/3 * (∑ a, ∑ x, w a x * (P x-P (x+v a))) := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    simp only [currentErr, hq, if_true, J, L, P, fieldPlus]
    ring
  have hlin : ∑ a, ∑ x, w a x * (L x-L (x+v a)) =
      δ * gridPair ε (k.rescaled δ σ)
        (fun x => lap ε v φ x - β*k.apply (lap ε v φ) x) / ε := by
    rw [show w = (fun a => grad ε (v a) (k.apply φ)) by rfl, grid_difference v hε,
      ← k.apply_lap hk]
    exact congrArg (· / ε) (k.linear_pair β ε δ hδ _ σ)
  have hc : ∑ a, ∑ x, w a x * (P x-P (x+v a)) =
      gridPair ε P (k.apply (lap ε v φ)) / ε := by
    rw [k.apply_lap hk]
    exact grid_difference v hε P (k.apply φ)
  rw [hlin, hc] at he
  unfold P at he
  rw [k.cube_pair q ε δ hδ] at he
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_apply,
    driftTransport, ← mul_sum]
  rw [k.microdrift v β α ε δ hε, sum_comm]
  change ε^3 / (α*δ) * (∑ a, ∑ x, J a x * w a x) - _ =
    1/2 * (ε^3 / (α*δ) * (∑ a, ∑ x, w a x * k.currentErr β true x (x+v a) σ)) + _
  rw [he, drift0, cubeCorrection, cubicScale]
  field_simp
  ring

end Kac
end Kawasaki

