import Kawasaki.NoiseDerivative

/-! Uniform exponential estimate for the stationary convolution in
both regimes. The extra energy divided by the number of sites makes
the comparison strict even on the kernel of the covariance. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}

def excess (P : Measure (State N)) (K : Kac (Grid N)) (δ Q θ : ℝ) (u : Grid N → ℝ) :=
  log (moment P K δ exp u) - mgfCost*covariance K Q θ u - energy u / Fintype.card (Grid N)

namespace Steady
variable (h : Steady K β θ Q δ m P)
    (hm : |(m:ℝ)/Fintype.card (Grid N)| ≤ 1/2) (hβ : |β| ≤ 2)
    (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hk : K.TranslationInvariant) (hs : Stable K Q θ)
    (hl : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)

include h hm hβ hd hQ hk hs hl

theorem excess_slope (hu : u ∈ bandBox N) (hne : u ≠ 0) :
    ∃ d > 0, HasDerivAt (fun t => excess P K δ Q θ (direction u (relax K Q θ u) t)) d 0 := by
  have hpos := h.exp_pos u
  have hx := h.moment_deriv continuous_exp continuous_exp Real.hasDerivAt_exp u
    (relax K Q θ u)
  have he := ((hx.log (by rw [direction_zero]; exact hpos.ne')).sub
    ((covariance_deriv hk hs hu.1).const_mul mgfCost)).sub
    ((energy_deriv hk Q θ u).div_const (Fintype.card (Grid N):ℝ))
  rw [direction_zero] at he
  refine ⟨_,?_,he⟩
  have hv := band_small (K := K) hd hu (R := 1/4) (by linarith) hk
  have hd' := h.exponential_derivative hm hβ hd hQ hu.1 hv
  have hi : -(mgfCost*energy (K.apply u)) ≤
      derivative P K δ exp u (relax K Q θ u) / moment P K δ exp u :=
    (le_div_iff₀ hpos).mpr (by rw [neg_mul]; exact hd')
  have hn := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num : (-2:ℝ) < 0)
    (hs.decay_pos hu.1 hne)) (by positivity : (0:ℝ) < Fintype.card (Grid N))
  linarith [mul_nonneg mgfCost_pos.le (energy_nonneg (K.apply u))]

theorem laplace (hu : u ∈ bandBox N) :
    moment P K δ exp u ≤ exp (mgfCost*covariance K Q θ u + 1) := by
  have hc : Continuous (excess P K δ Q θ) :=
    (((h.moment_cont continuous_exp).log (fun v => (h.exp_pos v).ne')).sub
      (continuous_const.mul (covariance_cont _ _ _))).sub ((energy_cont _).div_const _)
  have he := (band_domain hk hs).maximum hc
    (fun _ hv hn => h.excess_slope hm hβ hd hQ hk hs hl hv hn) hu
  have h0 : moment P K δ exp 0 = 1 := by simp [moment,project_zero]
  rw [excess,excess,h0,zero_energy,zero_covariance,log_one,zero_div] at he
  rw [← log_le_iff_le_exp (h.exp_pos u)]
  linarith [(div_le_one (by positivity : (0:ℝ) < Fintype.card (Grid N))).mpr (band_energy hu)]

theorem site_laplace (x : Grid N) (r : ℝ) (hr : |r| ≤ 1) :
    (∫ w, exp (r * noise K δ w x) ∂P) ≤ exp
      (mgfCost*(∑ i ∈ freqBox N, K.auxVariance Q θ i)+1) := by
  have hu := site_band N x r hr
  apply le_trans _ ((h.laplace hm hβ hd hQ hk hs hl hu).trans
    (exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left
      (band_covariance hs hu) mgfCost_pos.le) le_rfl)))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [h.center] with w hw
  have he : ∑ x, noise K δ w x = 0 := fluct_center K δ w.1 hw
  simp only [project,evaluate,mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,he,mul_zero,
    sub_zero,ite_mul,zero_mul,_root_.one_mul,sum_ite_eq',mem_univ,if_true]

end Steady
end Kawasaki.Auxiliary
