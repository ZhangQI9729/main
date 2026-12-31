import Kawasaki.AuxVariance

/-! §3. The sampled auxiliary estimates collected in (e:rates).
In the critical case the linear temperature is identically 1, hence A=0
in this theorem, regardless of the nonlinear temperature. -/
open Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a b d g A R : ℝ} {F : Plane → ℝ}
  (h : RadialProfile F R)
include h

theorem diffusion_positive (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (ha : 0 < a) (hg : 0 < g) (hd : 0 < d) (hb : 0 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n)))) :
    0 < moment2 F / (4*a*g^2) := by
  obtain ⟨c,C,hc,_,he⟩ := aux_base_bounds h hf hn hg hd hb hb' hk
  exact aux_diffusion_pos hn ha hd hb' (h.low hn ha hg hb hb' hk) hc he

theorem rates (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (ha : 0 < a) (hg : 0 < g) (hd : 0 < d) (hb : 0 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) (hA : A < 4*π^2*(moment2 F / (4*a*g^2))) :
    let q n := fluctScale d b (mesh (size n))
    let ν := moment2 F / (4*a*g^2)
    (∃ l L T : ℝ, 0 < l ∧ 0 < L ∧ 0 < T ∧ ∀ᶠ n in atTop,
      RateBounds (K n) (q n) (β n) l L ∧
      (∀ i, InBox (size n) i → 0 ≤ (K n).auxVariance (q n) (β n) i ∧
        (K n).auxVariance (q n) (β n) i ≤ 4*T/(1+freqLen i)^2) ∧
      ∑ i ∈ freqBox (size n), (K n).auxVariance (q n) (β n) i ≤
        8*T*(1+|log (mesh (size n))|)) ∧
    (∀ k : Frequency, k ≠ 0 → 0 < 2*a*d^2*(ν*omega k-A) ∧
      Tendsto (fun n => (K n).auxDecay (q n) (β n) k) atTop (𝓝 (2*a*d^2*(ν*omega k-A))) ∧
      Tendsto (fun n => (K n).auxVariance (q n) (β n) k)
        atTop (𝓝 (1/(2*a*d^2*(ν*omega k-A))))) := by
  obtain ⟨c,C,hc,hC,he⟩ := aux_base_bounds h hf hn hg hd hb hb' hk
  have hl := h.low hn ha hg hb hb' hk
  have hν := aux_diffusion_pos hn ha hd hb' hl hc he
  refine ⟨?_,fun k hi => ⟨aux_stable ha hd hν.le hA hi,aux_decay_limit hn ha hb' hl ht k,
    aux_variance_limit hn ha hd hb' hl ht hν.le hA hi⟩⟩
  obtain ⟨l,L,hlo,hL,hu⟩ := aux_uniform_rates hn ha hd hb' hl ht hA hc hC he
  have hγ := rangeParam_limit hn g hb
  obtain ⟨D,hD,hs⟩ := h.decay hf (fun n => range_positive hg b (size n)) hγ
    (size_range hn hg hb hb') hk 1
  let T := (D+2*F 0)^2*g^2/d^2
  refine ⟨l,L,max 1 T/l,hlo,hL,by positivity,?_⟩
  filter_upwards [hu,hs,hγ.eventually (ge_mem_nhds zero_lt_one)] with n hu' hs' hγ'
  refine ⟨hu',hu'.variance_estimates hlo (fluct_pos hd _ _) ?_⟩
  intro k hi
  apply freq_square_le (T := D+2*F 0) hg hd
  have hx := hs' k hi
  rw [pow_one] at hx
  exact deleted_freq_decay (range_positive hg b (size n)) hγ' hi hD.le
    (mul_nonneg (by norm_num) (h.nonneg 0)) hx

end Kawasaki.RadialProfile
