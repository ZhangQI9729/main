import Kawasaki.RadiusContinuousStep
import Kawasaki.BlockCost

/-! Control of the negative Besov norm of the difference by its continuous representative. -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

open Chaos



theorem radius_besov_step (hD : 0 < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ (i : ℕ) (R : ℝ), 1 ≤ i → i ≤ R → R ≤ (i:ℝ)+1 →
    ∀ (q : ℕ), q ≤ 3 → ∀ (v : Little h (-(1/12))), RealSpectrum (coeff h _ v) →
    ‖powerAt h (-(1/8)) D q false R (coeff h _ v) -
      powerAt h (-(1/8)) D q false i (coeff h _ v)‖ ≤
        (i:ℝ)^(-(1/4):ℝ) * (L * (1+‖v‖)^3) := by
  obtain ⟨L,hL,hb⟩ := h.radius_cont_step hD
  have hc := h.smoothC_pos
  refine ⟨2*h.smoothC*L,by positivity,fun i R hi hr ht q hq v hv => ?_⟩
  apply (little_norm_le h _ (by positivity)).mpr
  intro j
  rw [coeff_sub,powerAt_coeff,powerAt_coeff,
    ← show ∀ f g, fourierT (f-g) = fourierT f - fourierT g from
      fun f g => funext (fourierT_sub f g)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (weight_nonpos (by norm_num) _)).trans
  apply (h.block_bound _ _).trans
  exact (mul_le_mul_of_nonneg_left (hb i R hi hr ht q hq v hv)
    (by positivity : 0 ≤ 2*h.smoothC)).trans_eq (by ring)

end Cutoff

end Kawasaki

