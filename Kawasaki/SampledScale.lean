import Kawasaki.AuxScale
import Kawasaki.TemperatureLimit

/-! Verification of every bound in Scale and Critical for the sampled kernels. -/
open Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β θ : ℕ → ℝ} {a b d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
include h hf hn ha hg hd

theorem auxiliary_scale (hb : 0 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (θ n))
      atTop (𝓝 A)) (hA : A < 4*π^2*(moment2 F / (4*a*g^2)))
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hβ : Tendsto β atTop (𝓝 1)) :
    ∃ c B : ℝ, 0 < c ∧ 1 ≤ B ∧ ∀ᶠ n in atTop,
      Scale (K n) (β n) (θ n) (fluctScale d b (mesh (size n)))
        (amplitude d b (mesh (size n))) (m n) c B := by
  obtain ⟨⟨l,L,T,hl,hL,hT,hr⟩,_⟩ := h.rates hf hn ha hg hd hb hb' hk ht hA
  obtain ⟨U,hU,hsum⟩ := h.kacsums hf hn hg hd hb hb' hk
  let B := 1 + L + 8*T + U + |M|
  have hB : 1 ≤ B := by unfold B; linarith [abs_nonneg M]
  have hB1 : L ≤ B := by unfold B; linarith [abs_nonneg M]
  have hB2 : 8*T ≤ B := by unfold B; linarith [abs_nonneg M]
  have hB3 : U ≤ B := by unfold B; linarith [abs_nonneg M]
  have hB4 : |M| < B := by unfold B; linarith
  have hθ := stable_parameters (mesh_tendsto.comp hn) (fun _ => mesh_pos _) ha hb' ht
  have he : Tendsto (fun n => B*amplitude d b (mesh (size n))) atTop (𝓝 0) :=
    by simpa using (amplitude_zero hn hb d).const_mul B
  have habs (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 1)) : ∀ᶠ n in atTop, |x n| ≤ 2 :=
    hx.abs.eventually (ge_mem_nhds (show |(1:ℝ)| < 2 by norm_num))
  refine ⟨l,B,hl,hB,?_⟩
  filter_upwards [hk,hr,hsum,(fluct_limit hn hd hb').eventually (eventually_ge_atTop 1),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4)),hm.abs.eventually (ge_mem_nhds hB4),
    habs β hβ,habs θ hθ] with n hk' hr' hsum' hQ hsmall hm' hβ' hθ'
  have hq := zero_lt_one.trans_le hQ
  refine ⟨hl,hB,by have := mesh_pos (size n); unfold amplitude; positivity,hsmall,
    by rw [mesh_card]; rfl,hQ,by rw [div_div]; exact hm',hβ',hθ',hk'.invariant,
    hsum'.2.trans (mul_le_mul_of_nonneg_right hB3 hq.le),?_,?_,?_⟩
  · intro i hi hi'
    have hbnd := hr'.1 i hi hi'
    exact ⟨hbnd.1,hbnd.2.trans (mul_le_mul_of_nonneg_right hB1
      (zero_le_one.trans (rateWeight_ge_one hQ hi')))⟩
  · intro i hi
    have hbnd := hr'.2.1 i hi
    exact ⟨hbnd.1,hbnd.2.trans (div_le_div_of_nonneg_right (by linarith : 4*T ≤ B)
      (sq_nonneg _))⟩
  · exact hr'.2.2.trans (mul_le_mul_of_nonneg_right hB2 (zero_le_one.trans (width_one _)))

theorem critical_scale (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A) :
    ∃ c B : ℝ, 0 < c ∧ 1 ≤ B ∧ ∀ᶠ n in atTop,
      Critical (K n) (β n) (fluctScale d (1/2) (mesh (size n)))
        (amplitude d (1/2) (mesh (size n))) (m n) c B (d^4) (2*a*d^2*A)
        ((K n).counterterm d (1/2)) := by
  have hb : 0 < (1:ℝ)/2 := by norm_num
  have hb' : (1:ℝ)/2 < 1 := by norm_num
  have hν := h.diffusion_positive hf hn ha hg hd hb hb' hk
  obtain ⟨_,_,hlog⟩ := h.kaclog hf hn hg hd hb hb' hk
  obtain ⟨ht,_⟩ := critical_parameters (mesh_tendsto.comp hn) (fun _ => mesh_pos _) hlog hβ
  have hθ : Tendsto (fun n => tempScale (mesh (size n)) (accel a (1/2) (mesh (size n))) 1)
      atTop (𝓝 0) := by simp [tempScale]
  obtain ⟨c,B,hc,hB,hs⟩ := h.auxiliary_scale hf hn ha hg hd hb hb' hk hθ (by positivity) hm ht
  refine ⟨c,B,hc,hB,?_⟩
  filter_upwards [hs,hβ,ht.eventually (le_mem_nhds hb')] with n hs' hβ' ht'
  refine ⟨hs',?_,?_,(K n).variance_sum_one _ _,ht'⟩
  · rw [fluct_amplitude (mesh_pos _),show (4:ℝ)*(1/2)-2 = 0 by norm_num,rpow_zero,mul_one]
  · have he := mesh_pos (size n)
    rw [hβ',critical_beta_power he,fluct_power he,show (2:ℝ)*(1/2)-2 = -1 by norm_num,
      rpow_neg_one]
    field_simp
    ring

end Kawasaki.RadialProfile
