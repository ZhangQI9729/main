import Kawasaki.MildIntegral

/-! Time Hölder at exponents 8 and 8/7 yields the full dyadic gain for the forced term. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

def forcedCost (ν : ℝ) (j : ℕ) :=
  (2*width j)^2 * dyadicWeight (1/8) j * (((ν/2)*width j^4)⁻¹)^((7:ℝ)/8)

theorem forced_block_bound (H : Cutoff ρ) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 ≤ t → ∀ {F : ℝ → Spectrum} {f : ℝ → ℝ},
      (∀ k, Integrable (fun r => F r k) (timeLaw t)) → MemLp f 8 (timeLaw t) →
      (∀ r, BesovBound ρ roughOrder (F r) (f r)) → ∀ j,
      ‖block ρ j (convolution ν t F)‖ ≤ C * forcedCost ν j * eighth f t := by
  obtain ⟨C,hC,hk⟩ := heat_bound H 1
  refine ⟨C,hC,?_⟩
  intro t ht F f hi hf hb j
  have hw := width_pos j
  have hp : 0 < ν/2*width j^4 := by positivity
  have hh := relax_holder hp ht hf (fun r => (hb r).nonneg)
  have he := damped_int hp.le (hf.integrable (by norm_num))
  have h8 := eighth_nonneg f t
  have hd := weight_pos (1/8) j
  apply (ContinuousMap.norm_le _ (by unfold forcedCost; positivity)).mpr
  intro x
  rw [forced_block hν.le hi,norm_neg]
  let K := C * (2*width j)^2 * dyadicWeight (1/8) j
  refine (norm_integral_le_of_norm_le (he.const_mul K) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    refine ((block _ _ _).norm_coe_le_norm x).trans ((hk j _
      (mul_nonneg hν.le (sub_nonneg.mpr hr.2)) _ (Or.inr one_ne_zero) _ (hb r)).trans ?_)
    rw [heatCost,pow_one,relax,show -(width j)^4*(ν*(t-r)/2) =
      -(ν/2*width j^4)*(t-r) by ring]
    unfold K
    exact le_of_eq (by ring)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ K by unfold K; positivity)).trans_eq
    (by unfold K forcedCost; ring)

end Kawasaki.Comparison

