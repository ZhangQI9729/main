import Kawasaki.SymbolDecay

/-! Control of translates in total variation. We use this to prove a uniform
gap in the intermediate frequency range without a compactness argument. -/
open Filter Finset
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {G : Type*} [AddCommGroup G] [Fintype G]

def shiftCost (f : G → ℝ) (d : G) := ∑ x, |f (x+d) - f x|

theorem shiftCost_add (f : G → ℝ) (a b : G) :
    shiftCost f (a+b) ≤ shiftCost f b + shiftCost f a := by
  unfold shiftCost
  conv_rhs => lhs; rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => |f (x+b) - f x|)]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← add_assoc]
  exact abs_sub_le _ (f (x+a)) _

theorem shiftCost_nsmul (f : G → ℝ) (a : G) (j : ℕ) :
    shiftCost f (j • a) ≤ j * shiftCost f a := by
  induction j with
  | zero => simp [shiftCost]
  | succ j ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul, add_comm _ (shiftCost f a)]
    exact (shiftCost_add f _ _).trans (add_le_add le_rfl ih)

theorem shiftCost_triangle (f g : G → ℝ) (a : G) :
    shiftCost f a ≤ shiftCost g a + 2 * ∑ x, |g x - f x| := by
  unfold shiftCost
  rw [two_mul]
  conv_rhs => rhs; lhs; rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => |g x - f x|)]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [Equiv.coe_addRight]
  rw [abs_sub_comm (g (x+a)) (f (x+a))]
  linarith [abs_sub_le (f (x+a)) (g (x+a)) (f x), abs_sub_le (g (x+a)) (g x) (f x)]

variable {N : ℕ} {F : Plane → ℝ} {R γ : ℝ}

theorem Kac.Sampled.shiftCost_bound {K : Kac (Grid N)}
    (hk : K.Sampled F γ) (hF : 0 ≤ F 0) (hm : 1/2 ≤ puncturedMass N γ F)
    (hγ : 0 < γ) (h1 : γ ≤ 1) {C : ℝ}
    (hc : ∀ i, ∑ x : Grid N, |forward (axes N i) (restored F γ) 1 x| ≤ C*γ^1)
    (i : Fin 2) : shiftCost (K.K 0) (axes N i) ≤ (C+4*F 0)*γ := by
  have hp : 0 < puncturedMass N γ F := by linarith
  have hd : ∑ x : Grid N, |restored F γ x - K.K 0 x| =
      γ^2 / puncturedMass N γ F * F 0 := by
    simp [restored_eq, hk.row, apply_ite abs, abs_of_nonneg (by positivity :
      0 ≤ γ^2 / puncturedMass N γ F * F 0)]
  refine (shiftCost_triangle _ (restored F γ) _).trans ?_
  rw [hd, add_mul]
  refine add_le_add (by simpa only [pow_one] using hc i) ?_
  have hq : γ^2 / puncturedMass N γ F ≤ 2*γ := by
    rw [div_le_iff₀ hp]; nlinarith [mul_le_mul_of_nonneg_left hm hγ.le]
  linarith [mul_le_mul_of_nonneg_right hq hF]

theorem RadialProfile.small_shifts (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    {size : ℕ → ℕ} {s : ℕ → ℝ} {K : ∀ n, Kac (Grid (size n))}
    (hp : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hs : Tendsto (fun n => s n * size n) atTop atTop)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (s n)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n in atTop, ∀ i : Fin 2, ∀ j : ℕ, j*s n ≤ δ →
      shiftCost ((K n).K 0) (j • axes (size n) i) ≤ 1/2 := by
  obtain ⟨C,hC,hc⟩ := h.smoothdiff hf hp h0 hs 1
  have hf0 := h.nonneg 0
  have hd : 0 < C+4*F 0 := by positivity
  refine ⟨min 1 ((1/2)/(C+4*F 0)), by positivity, min_le_left _ _, ?_⟩
  filter_upwards [hk, hc, h.mass_half hp h0 hs, h0.eventually (ge_mem_nhds zero_lt_one)]
    with n hn hb hm h1
  intro i j hj
  refine (shiftCost_nsmul _ _ _).trans ((mul_le_mul_of_nonneg_left
    (hn.shiftCost_bound hf0 hm (hp _) h1 hb i) (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_assoc, mul_right_comm]
  exact (le_div_iff₀ hd).mp (le_min_iff.mp hj).2

end Kawasaki
