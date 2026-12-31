import Kawasaki.ThermalEnvelope

/-! Construct the common pointwise envelope required by the replacement
proof, from the actual Kac and annular samples. -/
open Filter Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
open Kac
variable {F P : Plane → ℝ} {g b R ζ : ℝ} {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {β : ℕ → ℝ}

def thermalMajorant {N : ℕ} (k : Kac (Grid N)) (g b T ζ : ℝ) (σ : Config (Grid N)) :=
  T * mesh N ^ (-ζ) * k.fieldRatio (rangeParam g b (mesh N)) σ ^ 3

theorem RadialProfile.thermal (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    (ha : AnnularProfile P) (hp : ContDiff ℝ ∞ P)
    (hn : Tendsto size atTop atTop) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hz : 0 < ζ) (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hβ : ThermalTemperature size β g b) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ᶠ n in atTop, ∀ i,
      (K n).Thermal (β n) (annularSample P b (size n)) (axes (size n) i)
        (rangeParam g b (mesh (size n))) (annularError g b (mesh (size n)))
        (thermalMajorant (K n) g b T ζ) := by
  have hb0 : 0 < b := by linarith
  have h0 := rangeParam_limit hn g hb0
  have hu := annularError_limit hn hb hb' hg
  obtain ⟨c,hc,he⟩ := h.entry_bound (fun n => range_positive hg b (size n))
    h0 (size_range hn hg hb0 hb') hk
  obtain ⟨B,hB,hd⟩ := h.bond hf hn hg hb0 hb' hz hk
  obtain ⟨_,_,hpa⟩ := ha.eventually_bounds h hn hg hb hb' hk
  obtain ⟨C,hC,hr⟩ := ha.linear hp h hn hg hb hb' hk
  let D := (C+1+8*g^4)/lower 2
  have hD : 0 < D := by unfold D; have := lower_pos 2; positivity
  let T := 1+c+B+D
  have hT : 1 ≤ T := by unfold T; linarith
  refine ⟨T,hT,?_⟩
  filter_upwards [he, hd, hpa, hr, hβ, h0.eventually (ge_mem_nhds zero_lt_one),
    hu.eventually (ge_mem_nhds zero_lt_one)] with n hce hd' hpn hl ht h1 hu1
  intro i
  let ε := mesh (size n)
  let γ := rangeParam g b ε
  let Y := (K n).fieldRatio γ
  have he0 : 0 < ε := mesh_pos _
  have he1 : ε ≤ 1 := mesh_le_one _
  have hγ : 0 < γ := range_positive hg _ _
  have hu0 := annularError_pos hg hb he0 he1
  have hL : 1 ≤ ε^(-ζ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he0 he1 (by linarith)
  have hT' := le_mul_of_one_le_right (zero_le_one.trans hT) hL
  have hy (σ) : 1 ≤ Y σ := (K n).ratio_one hγ _
  have hw (σ) : T*ε^(-ζ) ≤ thermalMajorant (K n) g b T ζ σ :=
    le_mul_of_one_le_right (zero_le_one.trans (hT.trans hT')) (one_le_pow₀ (hy σ))
  refine ⟨temperature_bound ht hu1, hγ.le, h1, hu0.le, hu1,
    fun σ => hT.trans (hT'.trans (hw σ)), ?_, ?_, ?_, ?_⟩
  · intro σ x
    refine ((K n).field_ratio hγ σ x).trans (mul_le_mul_of_nonneg_left ?_ hγ.le)
    exact ((K n).ratio_three hγ σ).trans (le_mul_of_one_le_left
      (zero_le_one.trans (one_le_pow₀ (hy σ))) (hT.trans hT'))
  · intro σ x
    apply (bar_bound hpn.nonneg hpn.mass hγ hu0 hu1 ht (range_sq_annular hg hb he0 he1)
      hC σ x (hl σ x)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((show D ≤ T by unfold T; linarith).trans hT')
        (zero_le_one.trans (one_le_pow₀ (hy σ)))) hγ.le) hu0.le
  · intro σ x
    rw [abs_of_nonneg ((K n).nonneg _ _), mul_comm (rangeParam g b (mesh (size n)) ^ 2)]
    exact (hce.1 x _).trans (mul_le_mul_of_nonneg_right
      ((show c ≤ T by unfold T; linarith).trans (hT'.trans (hw σ))) (sq_nonneg _))
  · intro σ x
    apply (hd' σ x i).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right (show B ≤ T by unfold T; linarith)
        (zero_le_one.trans hL)) ((K n).ratio_three hγ σ) (zero_le_one.trans (hy σ))
        (zero_le_one.trans (hT.trans hT'))) (sq_nonneg γ)

end Kawasaki
