import Kawasaki.Mixed

/-! The ℓ¹ norms of the mixed differences of the annular weights are
O(L^(-m)), uniformly over the choice of m coordinate directions. -/
open Filter Finset MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {N : ℕ} {F : Plane → ℝ} {γ b : ℝ}

theorem AnnularProfile.zero (h : AnnularProfile F) : F 0 = 0 := by
  by_contra ht
  have := h.inner _ ht
  norm_num at this

theorem AnnularProfile.restored (h : AnnularProfile F) (γ : ℝ) :
    (Kawasaki.restored F γ : Grid N → ℝ) = sampled F γ := by
  ext; simp [restored_eq, h.zero]

theorem AnnularProfile.mixed_le (h : AnnularProfile F) {m : ℕ} {C : ℝ}
    (hc : 0 < C) (hγ : 0 < γ) (h1 : γ ≤ 1) (hbox : 2+m ≤ γ*N)
    (hm : 1/2 ≤ puncturedMass N γ F) {l : List (Fin 2)} (hl : l.length = m)
    (hC : ∀ x, |mixed (scaledAxes γ) F l x| ≤ C*γ^m) :
    ∑ x : Grid N, |mixed (axes N) (sampled F γ) l x| ≤
      2*C*γ^m * gridMass N γ (boxCutoff (2+m)) := by
  have hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ 2 := by simpa only [abs_of_pos (by norm_num : (0:ℝ)<2)] using h.box
  have hp : 0 < puncturedMass N γ F := by linarith
  have hb : γ^2 / puncturedMass N γ F ≤ 2*γ^2 := by
    rw [div_le_iff₀ hp]; nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg γ)]
  rw [gridMass, mul_sum, mul_sum, ← h.restored]
  refine sum_le_sum fun x _ => ?_
  unfold Kawasaki.restored
  rw [mixed_mul, mixed_sample hr hγ h1 l (by rwa [hl]), abs_mul,
    abs_of_pos (by positivity : 0 < γ^2 / puncturedMass N γ F)]
  let y := samplePoint γ (centered x)
  by_cases hz : mixed (scaledAxes γ) F l y = 0
  · change _ * |mixed (scaledAxes γ) F l y| ≤ _
    rw [hz,abs_zero,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (le_max_left _ _))
  have hy := mixed_support hr hγ h1 l y hz
  rw [hl] at hy
  have hcut : 1 ≤ boxCutoff (2+m) y := le_max_of_le_right (by linarith)
  refine (mul_le_mul hb (hC _) (abs_nonneg _) (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcut (sq_nonneg _)) (show 0 ≤ 2*C*γ^m by positivity))
  exact le_of_eq (by ring)

theorem AnnularProfile.mixed_sum (h : AnnularProfile F) (hf : ContDiff ℝ ∞ F)
    {size : ℕ → ℕ} (hn : Tendsto size atTop atTop) (hb : 1/2 ≤ b) (hb' : b < 1) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ l : List (Fin 2), l.length = m →
      ∑ x, |mixed (axes (size n)) (annularSample F b (size n)) l x| ≤
        B * annulusStep b (mesh (size n)) ^ m := by
  let s (n : ℕ) := annulusStep b (mesh (size n))
  have hp : ∀ n, 0 < s n := fun _ => annulusStep_pos hb _
  have h0 := annulusStep_limit hn hb
  have hs := annulus_inside hn hb hb'
  obtain ⟨C,hC,hbnd⟩ := mixed_bound hf h.box m
  let H := boxCutoff (2+m)
  let D := |∫ x, H x|+1
  have hD : 0 < D := by unfold D; positivity
  have hlt : (∫ x, H x) < D := by unfold D; linarith [le_abs_self (∫ x, H x)]
  have ht := gridMass_limit hp h0 hs (boxCutoff_cont (2+m)) (boxCutoff_support _)
  refine ⟨2*C*D, by positivity, ?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds hlt), h.mass_half hp h0 hs,
    h0.eventually (ge_mem_nhds zero_lt_one), hs.eventually (eventually_ge_atTop (2+m:ℝ))]
    with n hn' hm h1 hbox
  intro l hl
  refine (h.mixed_le hC (hp n) h1 hbox hm hl (hbnd l hl _ (hp n))).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2*C*s n^m by have := hp n; positivity))
  exact le_of_eq (by unfold s; ring)

end Kawasaki
