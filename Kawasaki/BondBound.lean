import Kawasaki.BondScale

/-! §5, l:ann. The entire corrected-bond estimate is reduced to moments of the
maximum uncorrected field, with an arbitrarily small additional power loss. -/
open Filter Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {F : Plane → ℝ} {R g b ζ : ℝ}

theorem RadialProfile.bond (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    (hn : Tendsto size atTop atTop) (hg : 0 < g) (hb : 0 < b) (hb' : b < 1)
    (hz : 0 < ζ) (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n)))) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in atTop, ∀ σ x i,
      let ε := mesh (size n)
      let γ := rangeParam g b ε
      |(K n).corrected σ x (x+axes (size n) i)| ≤
        γ^2 * (T * ε^(-ζ) * (1+(K n).maxField σ/γ)) := by
  obtain ⟨m,D,hD,hs⟩ := interpolation_step hg hb hz
  obtain ⟨B,hB,hbnd⟩ := sup_bound h.continuous h.box
  obtain ⟨C,hC,hi⟩ := discrete_interpolation m
  have hp : ∀ n, 0 < rangeParam g b (mesh (size n)) := fun _ => range_positive hg b _
  have h0 := rangeParam_limit hn g hb
  have hbox := size_range hn hg hb hb'
  obtain ⟨q,hq,hd⟩ := h.smoothdiff hf hp h0 hbox (m+2)
  have hc : 0 < C := by linarith
  refine ⟨C*(1+2*B+q*D)/g+8*B, by positivity, ?_⟩
  filter_upwards [hk, hd, h.mass_half hp h0 hbox, h0.eventually (ge_mem_nhds zero_lt_one)]
    with n hkn hh hm h1
  intro σ x i
  let ε := mesh (size n)
  let γ := rangeParam g b ε
  have he : 0 < ε := mesh_pos _
  have he1 : ε ≤ 1 := mesh_le_one _
  have hγ : 0 < γ := hp n
  obtain ⟨j,hj,hl,hu⟩ := hs ε he he1
  have hH := (K n).maxField_nonneg σ
  have hL : 1 ≤ ε ^ (-ζ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he1 (by linarith)
  have hbase := hi (axes (size n) i) (fullField F γ σ) j
    ((K n).maxField σ + 2*B*γ^2) (q*γ^(m+2)) hj (by positivity) (by positivity)
    (hkn.fullField_le hm hbnd σ) (fullField_high (hh i) σ) x
  refine interpolate_combine hH hB.le hD.le hC hγ h1 hg hL hq.le hl ?_
    (hkn.corrected_le hm hbnd σ x (axes (size n) i))
  apply hbase.trans
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply add_le_add le_rfl
  rw [mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left hu hq.le

end Kawasaki
