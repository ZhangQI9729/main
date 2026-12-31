import Kawasaki.KacSums

/-! §1 e:ren and §2 e:kaclog. The zero mode is explicitly removed. -/
open Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {N : ℕ} {γ c C A d b g : ℝ} {K : Kac (Grid N)}

def Kac.counterterm (K : Kac (Grid N)) (d b : ℝ) :=
  (∑ k ∈ (freqBox N).erase 0, K.symbol (index N k)^2 / (1-K.symbol (index N k))) /
    fluctScale d b (mesh N)

theorem Kac.counterterm_nonneg (K : Kac (Grid N)) (d b : ℝ) :
    0 ≤ K.counterterm d b := by
  unfold counterterm fluctScale
  refine div_nonneg (sum_nonneg fun k _ => div_nonneg (sq_nonneg _)
    (sub_nonneg.mpr ((le_abs_self _).trans (K.symbol_le _)))) (by positivity)

theorem UniformGap.positive (h : UniformGap K γ c C) (hc : 0 < c) (hγ : 0 < γ)
    {k : Frequency} (hk : k ∈ (freqBox N).erase 0) :
    0 < 1-K.symbol (index N k) := by
  obtain ⟨h0,hb⟩ := mem_erase.mp hk
  have hlen := freqLen_pos h0
  have he := mesh_pos N
  exact lt_of_lt_of_le (by unfold gapWeight; positivity) (h k (mem_freqBox.mp hb)).1

theorem UniformGap.green (h : UniformGap K γ c C) (hc : 0 < c) (hγ : 0 < γ)
    {k : Frequency} (hk : k ∈ (freqBox N).erase 0) :
    K.symbol (index N k)^2 / (1-K.symbol (index N k)) ≤
      (K.symbol (index N k)^2 + (freqLen k^2)⁻¹ / (mesh N / γ)^2) / c := by
  obtain ⟨h0,hb⟩ := mem_erase.mp hk
  have he := mesh_pos N
  have hl := freqLen_pos h0
  have hgap := (h k (mem_freqBox.mp hb)).1
  unfold gapWeight at hgap
  rcases min_choice ((mesh N / γ * freqLen k)^2) 1 with ht|ht
  · rw [ht] at hgap
    refine (div_le_div₀ zero_le_one (K.square_bound _) (by positivity) hgap).trans ?_
    apply le_trans _ (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (sq_nonneg _)) hc.le)
    exact le_of_eq (by field_simp)
  · rw [ht, mul_one] at hgap
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hc hgap).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hc.le)

theorem UniformGap.green_sum_bound (h : UniformGap K γ c C) (hc : 0 < c) (hγ : 0 < γ) :
    ∑ k ∈ (freqBox N).erase 0, K.symbol (index N k)^2 / (1-K.symbol (index N k)) ≤
      (∑ k, K.symbol k^2 + 8*(1+|log (mesh N)|) / (mesh N / γ)^2) / c := by
  apply (sum_le_sum fun _ hk => h.green hc hγ hk).trans
  apply (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)).trans
  rw [← sum_div, sum_add_distrib, ← sum_div, sum_index N (fun x => K.symbol x^2)]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (div_le_div_of_nonneg_right (green_sum N) (sq_nonneg _))) hc.le

theorem UniformGap.log_bound (h : UniformGap K (rangeParam g b (mesh N)) c C)
    (hc : 0 < c) (hg : 0 < g) (hd : 0 < d) (ha : 0 ≤ A)
    (hs : ∑ k, K.symbol k^2 ≤ A * fluctScale d b (mesh N)) :
    |K.counterterm d b| ≤ ((A+8*g^2/d^2)/c)*(1+|log (mesh N)|) := by
  have he := mesh_pos N
  have hγ := range_positive hg b N
  have hq : 0 < fluctScale d b (mesh N) := by unfold fluctScale amplitude; positivity
  have ht : 0 < physRange g b (mesh N) := div_pos he hγ
  let L := 1+|log (mesh N)|
  have h1 : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have hh : (8*L) / (mesh N/rangeParam g b (mesh N))^2 =
      (8*g^2/d^2)*L*fluctScale d b (mesh N) := by
    change (8*L) / physRange g b (mesh N)^2 = _
    rw [div_eq_iff (by positivity), mul_assoc, fluct_range he]
    field_simp
  rw [abs_of_nonneg (K.counterterm_nonneg d b), Kac.counterterm, div_le_iff₀ hq]
  apply (h.green_sum_bound hc hγ).trans
  rw [hh]
  apply le_trans (div_le_div_of_nonneg_right (add_le_add
    (hs.trans (le_mul_of_one_le_left (mul_nonneg ha hq.le) h1)) le_rfl) hc.le)
  unfold L
  exact le_of_eq (by ring)

theorem RadialProfile.kaclog {size : ℕ → ℕ} {S : ∀ n, Kac (Grid (size n))}
    {F : Plane → ℝ} {R : ℝ} (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    (hn : Tendsto size atTop atTop) (hg : 0 < g) (hd : 0 < d) (hb : 0 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (S n).Sampled F (rangeParam g b (mesh (size n)))) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop,
      |(S n).counterterm d b| ≤ L * (1+|log (mesh (size n))|) := by
  obtain ⟨A,hA,hs⟩ := h.kacsums hf hn hg hd hb hb' hk
  obtain ⟨c,C,hc,_,hgap⟩ := h.gap hf (fun n => range_positive hg b (size n))
    (rangeParam_limit hn g hb) (size_range hn hg hb hb') hk
  refine ⟨(A+8*g^2/d^2)/c, by positivity, ?_⟩
  filter_upwards [hs,hgap] with n hs' h'
  exact h'.log_bound hc hg hd hA.le (hs'.1.trans hs'.2)

end Kawasaki
