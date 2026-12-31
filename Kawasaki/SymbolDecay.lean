import Kawasaki.ForwardFourier

/-! §2, l:kac, the decay in e:symbol, including the uniform cost of removing
the diagonal of the sampled kernel. -/
open Filter Finset MeasureTheory
open scoped Topology ContDiff ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ} {F : Plane → ℝ} {R γ : ℝ}

theorem Kac.Sampled.restored_transform {K : Kac (Grid N)}
    (hk : K.Sampled F γ) (k : Grid N) :
    rawFT (fun x => (restored F γ x : ℂ)) k =
      ((K.symbol k + γ^2 / puncturedMass N γ F * F 0 : ℝ) : ℂ) := by
  have hh : ∑ x, (sampled F γ x : ℂ) * conj (mode k x) = (K.symbol k : ℂ) := by
    simpa only [map_sum, map_mul, Complex.conj_ofReal, hk.row] using
      (congrArg (starRingEnd ℂ) (K.symbol_complex hk.invariant k)).symm
  simp only [rawFT, restored_eq, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero,
    add_mul, sum_add_distrib, hh]
  simp

theorem symbol_decay_bound {K : Kac (Grid N)} (hk : K.Sampled F γ) {B : ℝ} {m : ℕ}
    (hF : 0 ≤ F 0) (hm : 1/2 ≤ puncturedMass N γ F) (hγ : 0 < γ)
    (h : ∀ i : Fin 2, ∑ x : Grid N, |forward (axes N i) (restored F γ) m x| ≤ B*γ^m)
    {k : Frequency} (hbox : InBox N k) :
    |K.symbol (index N k)| ≤ max B (2^m) / (1 + mesh N / γ * freqLen k)^m +
      2 * F 0 * γ^2 := by
  let t := mesh N / γ * freqLen k
  have ht : 0 ≤ t := mul_nonneg (div_nonneg (mesh_pos N).le hγ.le) (freqLen_nonneg _)
  have ht' : 0 < (1+t)^m := by positivity
  have hδ : 0 ≤ 2 * F 0 * γ^2 := by positivity
  rcases le_total t 1 with hl|hl
  · refine (K.symbol_le _).trans ((le_add_of_le_of_nonneg ?_ hδ))
    rw [le_div_iff₀ ht', one_mul]
    exact (pow_le_pow_left₀ (by positivity) (show 1+t ≤ 2 by linarith) m).trans
      (le_max_right _ _)
  have hd := forward_decay h hγ hbox
  rw [hk.restored_transform, Complex.norm_real, Real.norm_eq_abs] at hd
  have hp : 0 < puncturedMass N γ F := by linarith
  have he : |γ^2 / puncturedMass N γ F * F 0| ≤ 2*F 0*γ^2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ γ^2 / puncturedMass N γ F * F 0)]
    have hq : γ^2 / puncturedMass N γ F ≤ 2*γ^2 := by
      rw [div_le_iff₀ hp]; nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg γ)]
    exact (mul_le_mul_of_nonneg_right hq hF).trans (le_of_eq (by ring))
  apply (abs_sub_le (K.symbol (index N k)) (-(γ^2 / puncturedMass N γ F * F 0)) 0
    |>.trans' (by simp : |K.symbol (index N k)| ≤ |K.symbol (index N k) - 0|)).trans
  rw [sub_neg_eq_add, sub_zero, abs_neg]
  refine add_le_add ((le_div_iff₀ ht').mpr ?_) he
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 1+t ≤ 2*t by linarith) m) (abs_nonneg _)).trans (hd.trans (le_max_left _ _))

theorem RadialProfile.decay (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    {size : ℕ → ℕ} {s : ℕ → ℝ} {K : ∀ n, Kac (Grid (size n))} (hp : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) (hs : Tendsto (fun n => s n * size n) atTop atTop)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (s n)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ k : Frequency, InBox (size n) k →
      |(K n).symbol (index (size n) k)| ≤ C / (1 + mesh (size n) / s n * freqLen k)^m +
        2 * F 0 * s n^2 := by
  obtain ⟨B,hB,hb⟩ := h.smoothdiff hf hp h0 hs m
  refine ⟨max B (2^m), hB.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hk, h.mass_half hp h0 hs, hb] with n hn hm hd
  exact fun _ hbox => symbol_decay_bound hn (h.nonneg _) hm (hp n) hd hbox

end Kawasaki
