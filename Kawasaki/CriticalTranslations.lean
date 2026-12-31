import Kawasaki.BondSpectrum

/-! e:frac and e:trans5. In particular, the lattice difference bound
requires only the first moment of the nonlinear dissipation. -/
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

def deltaGrid (v : Grid N) (y : Grid N → ℝ) (x : Grid N) := y (x+v)-y x

def Shifts (K : Kac (Grid N)) (Q : ℝ) (p : ℕ) (L : ℝ) :=
  ∀ (f : Grid N → ℝ) (v : Grid N),
    momentGrid (deltaGrid v f) p ≤ L*‖gridPoint v‖*diss K Q p f

theorem mode_rate (hQ : 0 < Q) (hs : 0 < s)
    (hr : ∀ i, InBox N i → i ≠ 0 → s * freqLen i ≤ K.auxDecay Q 1 i)
    (hi : InBox N i) (v : Grid N) :
    ‖mode (index N i) v - 1‖^2 ≤ 4*((1+2*π)/s)*‖gridPoint v‖*K.auxDecay Q 1 i := by
  have hn := decay_nonneg K hQ i
  by_cases hi' : i = 0
  · rw [hi',show index N 0 = 0 by simp [index],mode_zero_left,sub_self,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (by positivity) (decay_nonneg _ hQ _)
  have he := mode_holder (by norm_num : (0:ℝ) < 1/2) (by norm_num) i v
  rw [mul_pow,← Real.sqrt_eq_rpow,Real.sq_sqrt (norm_nonneg _)] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (half_weight hi') (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hr i hi hi') (by positivity))
  exact le_of_eq (by field_simp; ring)

theorem linear_shift (hQ : 0 < Q) (hs : 0 < s) (hk : K.TranslationInvariant)
    (hr : ∀ i, InBox N i → i ≠ 0 → s * freqLen i ≤ K.auxDecay Q 1 i)
    (f : Grid N → ℝ) (v : Grid N) :
    momentGrid (deltaGrid v f) 2 ≤ 4*((1+2*π)/s)*‖gridPoint v‖*(Q*bond K f f) := by
  rw [← av_cx,show cx (deltaGrid v f) = gridShift v (cx f) - cx f by
    funext x; simp [cx,gridShift,deltaGrid],gridL2_fourier,bond_spectrum hk,mul_sum]
  refine sum_le_sum fun k hk' => ?_
  rw [gridShift_diff_dft,norm_mul,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mode_rate hQ hs hr (mem_freqBox.mp hk') v) (sq_nonneg _)

theorem nonlinear_shift (hQ : 0 < Q) (hs : 0 < s) (hk : K.TranslationInvariant)
    (hr : ∀ i, InBox N i → i ≠ 0 → s * freqLen i ≤ K.auxDecay Q 1 i) (n : ℕ) :
    Shifts K Q (2*n+2) ((2^n*2)^2*(4*((1+2*π)/s))*(2*(n+1:ℝ)^2)) := by
  intro f v
  let g := signedPower n ∘ f
  have he : momentGrid (deltaGrid v f) (2*n+2) ≤ (2^n*2)^2 * momentGrid (deltaGrid v g) 2 := by
    rw [momentGrid,momentGrid,← av_mul]
    refine av_mono fun x => ?_
    rw [sq_abs]
    exact signed_inverse n (f (x+v)) (f x)
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (linear_shift hQ hs hk hr g v) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (signed_bond K hQ n f)
    (by positivity : 0 ≤ 4*((1+2*π)/s)*‖gridPoint v‖))
    (by positivity : (0:ℝ) ≤ (2^n*2)^2)).trans
  exact le_of_eq (by ring)

theorem Ensemble.shifts (S : Ensemble) (hp : Even p) (hp' : 2 ≤ p) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, Shifts (S.K n) (S.Q n) p L := by
  obtain ⟨j,rfl⟩ := even_repr hp hp'
  let s := slopeGrid S.d S.c
  have hs : 0 < s := slopeGrid_pos S.hd S.hc
  refine ⟨(2^j*2)^2*(4*((1+2*π)/s))*(2*(j+1:ℝ)^2),by positivity,?_⟩
  filter_upwards [S.scales] with n a
  exact nonlinear_shift a.hQ hs a.invariant (fun _ hi hk => rate_linear S.hc a.decay hi hk) j

end Kawasaki.Auxiliary
