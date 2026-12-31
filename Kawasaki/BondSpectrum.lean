import Kawasaki.GridDissipation

/-! The quadratic bond form on all frequencies, with the zero
frequency included. The critical rate controls one spatial derivative. -/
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

theorem av_hat (f g : Grid N → ℝ) :
    av (fun x => f x*g x) = ∑ i ∈ freqBox N, (hat f i * conj (hat g i)).re := by
  have he := dft_inner (cx f) (cx g)
  conv_rhs at he => rw [sum_index]
  have hu : ((av (fun x => f x*g x)):ℂ) = ∑ i ∈ freqBox N, hat f i * conj (hat g i) := by
    apply Eq.trans _ he
    have ht : av (fun x => f x*g x) = (∑ x, f x*g x) / Fintype.card (Grid N) := by
      rw [av,mesh_card,div_inv_eq_mul,mul_comm]
    rw [ht]
    simp [cx]
  rw [← Complex.re_sum,← hu,Complex.ofReal_re]

theorem bond_spectrum (hk : K.TranslationInvariant) (Q : ℝ) (f : Grid N → ℝ) :
    Q * bond K f f =
      ∑ i ∈ freqBox N, K.auxDecay Q 1 i * ‖hat f i‖^2 := by
  rw [bond,av_hat,av_hat,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hat_apply hk,map_mul,Complex.conj_ofReal,mul_left_comm (hat f i),
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,
    ← Complex.ofReal_mul,Complex.ofReal_re,Kac.auxDecay,one_mul]
  ring

def slopeGrid (d c : ℝ) := min 1 (d^2)*c

theorem slopeGrid_pos {d : ℝ} (hd : 0 < d) (hc : 0 < c) : 0 < slopeGrid d c := by
  unfold slopeGrid; positivity

theorem rate_linear {d : ℝ} (hc : 0 < c)
    (he : RateBounds K (fluctScale d (1/2) (mesh N)) 1 c B)
    (hi : InBox N i) (hi' : i ≠ 0) :
    slopeGrid d c * freqLen i ≤ K.auxDecay (fluctScale d (1/2) (mesh N)) 1 i := by
  apply le_trans _ (he i hi hi').1
  rw [slopeGrid,mul_comm _ c,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have ht := unit_frequency hi'
  apply le_min
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (freqLen_nonneg i)).trans
    rw [one_mul]; exact le_self_pow₀ ht (by decide)
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (freqLen_nonneg i)).trans
    rw [fluct_power (mesh_pos _),show 2*(1/2:ℝ)-2 = -1 by norm_num,rpow_neg_one]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [inv_eq_one_div,le_div_iff₀' (mesh_pos _)]
    exact mesh_frequency_le hi

theorem decay_nonneg (K : Kac (Grid N)) (hQ : 0 < Q) (i : Frequency) :
    0 ≤ K.auxDecay Q 1 i := by
  rw [Kac.auxDecay,one_mul]
  exact mul_nonneg hQ.le (sub_nonneg.mpr ((le_abs_self _).trans (K.symbol_le _)))

theorem half_weight (hi : i ≠ 0) :
    (1 + omega i) ^ (1/2:ℝ) ≤ (1+2*π)*freqLen i := by
  have ht := unit_frequency hi
  have hl := freqLen_nonneg i
  rw [← Real.sqrt_eq_rpow,omega_len]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [one_le_pow₀ ht (n := 2),mul_nonneg pi_pos.le (sq_nonneg (freqLen i))]

end Kawasaki.Auxiliary
