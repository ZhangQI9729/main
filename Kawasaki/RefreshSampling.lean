import Kawasaki.RefreshBlock
import Kawasaki.BlockCost

/-! From uniform exponential moments at a point to polynomial moments
of the maximum of each trigonometric block. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}
variable {u : Spectrum} {m : ℤ} {n : ℕ}
variable {ρ : Plane → ℝ} {c : ℂ} {j p J : ℕ} {s : ℝ}

def componentCost (V : ℝ) (p : ℕ) := (p.factorial:ℝ)*(2*exp (mgfCost*(100*V)))

def supCost (V : ℝ) (p J : ℕ) :=
  2^p * ((24*(J:ℝ)+1)^2 * (2^p * (componentCost V p + componentCost V p)))

theorem supCost_pos (V : ℝ) (p J : ℕ) : 0 < supCost V p J := by
  unfold supCost componentCost; positivity

theorem sum_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (x+y)^p ≤ 2^p*(x^p+y^p) := by
  simpa only [Real.rpow_natCast] using sum_power_bound hx hy (Nat.cast_nonneg (α := ℝ) p)

namespace Gap
variable (h : Gap K β t l) (hs : Scheme K β t m)
    (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hL : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)
    (H : Cutoff ρ) (hV : 0 ≤ V)
    (hv : ∀ i ∈ freqBox N, 0 ≤ K.auxVariance Q β i ∧
      K.auxVariance Q β i ≤ V/(1+freqLen i)^2)
include h hs hd hQ hL H hV hv

theorem component (hc : ‖c‖ ≤ 1) (v : Torus) (j n p : ℕ) :
    avg K β t m n (fun _ z => |(c * piece ρ j δ z v).re|^p) ≤ componentCost V p := by
  have he := h.two_sided hs hd hQ hL (u := multiplier ρ j c v)
    (fun i _ => mult_bound H hc v i) n
  simp only [test_mult H] at he
  apply le_trans (b := avg K β t m n
    (fun _ z => (p.factorial:ℝ)*exp |(c * piece ρ j δ z v).re|))
  · apply hs.mono
    intro _ z _ _
    rw [mul_comm (p.factorial:ℝ)]
    exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (abs_nonneg _) p)
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (variance_mult H hc hV hv v j) mgfCost_pos.le))
      (by norm_num))) (by positivity)

theorem point (v : Torus) (j n p : ℕ) :
    avg K β t m n (fun _ z => ‖piece ρ j δ z v‖^p) ≤
      2^p*(componentCost V p+componentCost V p) := by
  apply le_trans (b := avg K β t m n (fun _ z =>
    2^p*(|(1 * piece ρ j δ z v).re|^p+|(-Complex.I * piece ρ j δ z v).re|^p)))
  · apply hs.mono
    intro _ z _ _
    apply le_trans _ (sum_power (abs_nonneg _) (abs_nonneg _) p)
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa using Complex.norm_le_abs_re_add_abs_im (piece ρ j δ z v)
  rw [avg_mul,avg_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (h.component hs hd hQ hL H hV hv (c := 1) (by simp) v j n p)
    (h.component hs hd hQ hL H hV hv (c := -Complex.I) (by simp) v j n p)) (by positivity)

theorem piece_moment (hJ : SamplingAt J) (hp : 0 < p) (j n : ℕ) :
    avg K β t m n (fun _ z => ‖piece ρ j δ z‖^p) ≤ supCost V p J * dyadicWeight 2 j := by
  apply le_trans (b := avg K β t m n (fun _ z =>
    2^p * ∑ x : Grid (sampleSize J (2^(j+1))), ‖piece ρ j δ z (gridPoint x)‖^p))
  · apply hs.mono
    intro _ z _ _
    simpa only [Real.rpow_natCast] using hJ.power (piece_support H j δ z)
      (Nat.cast_pos.mpr hp : (0:ℝ) < p)
  rw [avg_mul,avg_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
    h.point hs hd hQ hL H hV hv (gridPoint x) j n p) (by positivity : (0:ℝ) ≤ 2^p)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,supCost]
  have hc : 0 ≤ componentCost V p := by unfold componentCost; positivity
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sample_count J j) (by positivity)) (by positivity)).trans_eq (by ring)
end Gap
end Kawasaki.Refresh
