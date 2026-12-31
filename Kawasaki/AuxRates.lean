import Kawasaki.AuxGap

/-! §3 (e:rates). Uniform lower and upper estimates even for
a positive perturbation of the linear temperature. -/
open Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki

variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a b d g c C ν A : ℝ}

theorem aux_base_bounds {F : Plane → ℝ} {R : ℝ} (h : RadialProfile F R)
    (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (hg : 0 < g) (hd : 0 < d) (hb : 0 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n)))) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ᶠ n in atTop,
      RateBounds (K n) (fluctScale d b (mesh (size n))) 1 l L := by
  obtain ⟨u,v,hu,hv,hg'⟩ := h.gap hf (fun n => range_positive hg b (size n))
    (rangeParam_limit hn g hb) (size_range hn hg hb hb') hk
  exact ⟨u*min (d^2/g^2) 1,v*max (d^2/g^2) 1,by positivity,by positivity,
    hg'.mono fun _ hi => hi.auxiliary_base hg hd hu hv⟩

theorem aux_diffusion_pos (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d)
    (hb : b < 1) (hl : ∀ s, LowFrequency size K a b ν s) (hc : 0 < c)
    (h : ∀ᶠ n in atTop, RateBounds (K n) (fluctScale d b (mesh (size n))) 1 c C) :
    0 < ν := by
  let k : Frequency := (1,0)
  have hk : k ≠ 0 := by simp [k]
  have ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) 1)
      atTop (𝓝 0) := by simp [tempScale]
  have he := aux_decay_limit (β := fun _ => 1) (d := d) hn ha hb hl ht k
  have hx : c ≤ 2*a*d^2*(ν*omega k-0) := by
    apply ge_of_tendsto he
    filter_upwards [h,hn.eventually (eventually_ge_atTop 1),
      (fluct_limit hn hd hb).eventually (eventually_ge_atTop 1)] with n hn' hs hq
    have hi : InBox (size n) k := by simp [InBox,k,hs]
    exact (le_mul_of_one_le_right hc.le (rateWeight_ge_one hq hk)).trans (hn' k hi hk).1
  by_contra! ht'
  have he' := mul_nonpos_of_nonpos_of_nonneg ht' (omega_nonneg k)
  have hu := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*a*d^2 by positivity) he'
  linarith

theorem aux_low_bound (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d)
    (hb : b < 1) (hl : ∀ s, LowFrequency size K a b ν s)
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) (hν : 0 ≤ ν) (hA : A < 4*π^2*ν) (B : ℝ) :
    ∀ᶠ n in atTop, ∀ k : Frequency, k ≠ 0 → freqLen k^2 ≤ B →
      a*d^2*(4*π^2*ν-A) ≤ (K n).auxDecay (fluctScale d b (mesh (size n))) (β n) k := by
  obtain ⟨m,hm⟩ := exists_nat_gt (√B)
  let s := (freqBox m).erase 0
  have He : ∀ᶠ n in atTop, ∀ k ∈ s,
      a*d^2*(4*π^2*ν-A) ≤ (K n).auxDecay (fluctScale d b (mesh (size n))) (β n) k := by
    apply (eventually_all_finset s).mpr
    intro k hk
    have hk' := (mem_erase.mp hk).1
    have h1 := mul_le_mul_of_nonneg_left (lowest_omega hk') hν
    have hp : 0 < 4*π^2*ν-A := by linarith
    have h2 : a*d^2*(4*π^2*ν-A) < 2*a*d^2*(ν*omega k-A) := by
      linarith [mul_lt_mul_of_pos_left (show 4*π^2*ν-A < 2*(ν*omega k-A) by linarith)
        (show 0 < a*d^2 by positivity)]
    exact (aux_decay_limit hn ha hb hl ht k).eventually (le_mem_nhds h2)
  filter_upwards [He] with n h'
  intro k hk hl'
  have hk' : freqLen k ≤ √B := by
    rw [← sqrt_sq (freqLen_nonneg k)]
    exact sqrt_le_sqrt hl'
  exact h' k (mem_erase.mpr ⟨hk,mem_freqBox.mpr (inBox_of_freqLen (hk'.trans hm.le))⟩)

theorem aux_uniform_rates (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d)
    (hb : b < 1) (hl : ∀ s, LowFrequency size K a b ν s)
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) (hA : A < 4*π^2*ν) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ n in atTop, RateBounds (K n) (fluctScale d b (mesh (size n))) 1 c C) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ᶠ n in atTop,
      RateBounds (K n) (fluctScale d b (mesh (size n))) (β n) l L := by
  have hν := aux_diffusion_pos hn ha hd hb hl hc h
  let B := |2*a*d^2*A|+1
  have hB : 0 < B := by unfold B; positivity
  have hs := (temp_shift (d := d) ha ht).abs.eventually
    (ge_mem_nhds (show |2*a*d^2*A| < B by unfold B; linarith))
  have hQ := fluct_limit hn hd hb
  have hv : 0 < 4*π^2*ν-A := sub_pos.mpr hA
  refine ⟨min (c/2) (a*d^2*(4*π^2*ν-A)/(1+2*B/c)),C+B,by positivity,by positivity,?_⟩
  filter_upwards [h,hs,hQ.eventually (eventually_ge_atTop 1),
    hQ.eventually (eventually_ge_atTop (2*B/c)),
    aux_low_bound hn ha hd hb hl ht hν.le hA (2*B/c)] with n h' hs' h1 h2 he
  exact h'.shift hc hB.le (by positivity) h1 h2 hs' he

end Kawasaki
