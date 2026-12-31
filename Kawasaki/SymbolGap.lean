import Kawasaki.Phase

/-! §2, e:symbol. Two-sided bounds on the entire fundamental square.
Combining the upper bound with the two overlap inequalities also excludes
a negative eigenvalue near -1, uniformly even at low frequencies. -/
open Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {N : ℕ} {F : Plane → ℝ} {R γ : ℝ}

theorem cos_gap_le (t : ℝ) : 1 - cos t ≤ t^2/2 := by
  have h := cos_two_mul' (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  linarith [sin_sq_add_cos_sq (t/2), Real.sin_sq_le_sq (x := t/2)]

def gapWeight (N : ℕ) (γ : ℝ) (k : Frequency) := min ((mesh N / γ * freqLen k)^2) 1

theorem gapWeight_eq (N : ℕ) (hγ : 0 < γ) (k : Frequency) :
    gapWeight N γ k = (min (mesh N / γ * freqLen k) 1)^2 := by
  have h := mul_nonneg (div_nonneg (mesh_pos N).le hγ.le) (freqLen_nonneg k)
  unfold gapWeight
  rcases le_total (mesh N / γ * freqLen k) 1 with hl|hl
  · rw [min_eq_left hl, min_eq_left (pow_le_one₀ h hl)]
  · rw [min_eq_right hl, one_pow, min_eq_right (one_le_pow₀ hl)]

theorem Kac.gap_upper (K : Kac (Grid N)) (hγ : 0 < γ) (hs : K.Supported γ R)
    (k : Frequency) :
    1-K.symbol (index N k) ≤ max (2*π^2*R^2) 2 * gapWeight N γ k := by
  have hu : 1-K.symbol (index N k) ≤ 2 := by
    linarith [(abs_le.mp (K.symbol_le (index N k))).1]
  have hl : 1-K.symbol (index N k) ≤ 2*π^2*R^2*(mesh N / γ * freqLen k)^2 := by
    let B := 2*π^2*R^2*(mesh N / γ * freqLen k)^2
    have h (x : Grid N) : K.K 0 x * (1-(mode (index N k) x).re) ≤ K.K 0 x * B := by
      by_cases hx : K.K 0 x = 0
      · simp [hx]
      apply mul_le_mul_of_nonneg_left _ (K.nonneg _ _)
      rw [mode_scaled k hγ.ne']
      apply (cos_gap_le _).trans
      have ht := (dot_bound k γ x).trans (mul_le_mul_of_nonneg_left (hs x hx) (omega_nonneg k))
      rw [omega_eq] at ht
      unfold B
      rw [mul_pow, mul_pow _ (freqLen k), freqLen_sq]
      linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (mesh N / γ))]
    have ht := sum_le_sum (s := univ) fun x _ => h x
    simp only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul, K.mass, one_mul] at ht
    exact ht
  unfold gapWeight
  rcases min_choice ((mesh N / γ * freqLen k)^2) 1 with he|he
  · rw [he]; exact hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [he, mul_one]; exact hu.trans (le_max_right _ _)

def UniformGap (K : Kac (Grid N)) (γ c C : ℝ) : Prop :=
  ∀ k : Frequency, InBox N k →
    c * gapWeight N γ k ≤ 1-K.symbol (index N k) ∧
    1-K.symbol (index N k) ≤ C * gapWeight N γ k ∧
    c ≤ 1+K.symbol (index N k)

theorem gap_combine {w s c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hw : 0 ≤ w)
    (hl : c*w ≤ 1-s) (hn : c*w ≤ 1+s) (hu : 1-s ≤ C*w) :
    min c (2*c/(c+C))*w ≤ 1-s ∧ 1-s ≤ C*w ∧ min c (2*c/(c+C)) ≤ 1+s := by
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hw).trans hl, hu,
    le_trans (min_le_right _ _) ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < c+C)]
  linarith [mul_le_mul_of_nonneg_left hu hc.le, mul_le_mul_of_nonneg_left hn hC.le]

theorem RadialProfile.gap (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    {size : ℕ → ℕ} {s : ℕ → ℝ} {K : ∀ n, Kac (Grid (size n))}
    (hp : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hs : Tendsto (fun n => s n * size n) atTop atTop)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (s n)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, UniformGap (K n) (s n) c C := by
  obtain ⟨δ,hδ,h1,hd⟩ := h.small_shifts hf hp h0 hs hk
  let c := δ^2/16
  let C := max (2*π^2*R^2) 2
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨min c (2*c/(c+C)), C, by positivity, hC, ?_⟩
  filter_upwards [hk, hd, h0.eventually (ge_mem_nhds hδ)] with n hn hshift hle
  intro k hb
  have hl := (K n).gap_both (hp n) hle h1 hshift hb (by norm_num : (1:ℝ)^2 = 1)
  have hr := (K n).gap_both (hp n) hle h1 hshift hb (by norm_num : (-1:ℝ)^2 = 1)
  rw [mul_pow] at hl hr
  refine gap_combine hc hC (le_min (sq_nonneg _) zero_le_one) ?_ ?_
    ((K n).gap_upper (hp n) (hn.supported h) k)
  · rw [gapWeight_eq _ (hp n)]; unfold c; linarith
  · rw [gapWeight_eq _ (hp n)]; unfold c; linarith

end Kawasaki
