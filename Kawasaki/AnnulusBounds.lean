import Kawasaki.AnnulusGeometry

/-! The geometric hypotheses of the replacement estimates on both orientations
follow from the actual sampled profiles. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki

structure AnnulusBounds {N : ℕ} (K : Kac (Grid N)) (p : Grid N → ℝ) (L : ℕ) (D : ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ p z
  mass : ∑ z, p z = 1
  sep : ∀ z, p z ≠ 0 → ∀ x, K.K x (x+z) = 0
  left : ∀ i z, p z ≠ 0 → ∀ x, K.K (x+axes N i) (x+z) = 0 ∧ x+axes N i ≠ x+z
  right : ∀ i z, p z ≠ 0 → ∀ x, K.K (x-axes N i) (x+z) = 0 ∧ x-axes N i ≠ x+z
  support : ∀ z, p z ≠ 0 → ∃ i j : ℤ,
    i.natAbs ≤ 2*L ∧ j.natAbs ≤ 2*L ∧ z = i • axes N 0 + j • axes N 1
  upper : ∀ z, p z ≤ D * ((L:ℝ)^2)⁻¹

variable {N L : ℕ} {F P : Plane → ℝ} {γ R B b g : ℝ}

theorem AnnularProfile.bounds (h : AnnularProfile P) (hL : 0 < L) (hγ : 0 < γ)
    {K : Kac (Grid N)} (hk : K.Supported γ R) (ht : K.TranslationInvariant)
    (hbox : |R|+γ ≤ γ*N) (hr : |R|+γ < γ*L/2) (hs : ∀ x, |P x| ≤ B)
    (hm : 1/2 ≤ puncturedMass N (L:ℝ)⁻¹ P) :
    AnnulusBounds K (annularWeight P L) L (2*B) := by
  have hp : 0 < puncturedMass N (L:ℝ)⁻¹ P := by linarith
  refine ⟨sampled_nonneg h.nonneg hp, sampled_sum hp, ?_, ?_, ?_,
    fun _ hz => h.support_axes hL hz, ?_⟩
  · intro z hz x
    have hh := h.separated hL hz hγ hk ht hbox hr (d := 0) (by simpa using hγ.le) x
    simpa [show index N 0 = 0 by ext <;> simp [index]] using hh.1
  · intro i z hz x
    simpa only [index_axis] using h.separated hL hz hγ hk ht hbox hr (d := axisIndex i)
      (by simp [norm_smul,abs_of_pos hγ]) x
  · intro i z hz x
    simpa only [index_neg, index_axis, sub_eq_add_neg] using
      h.separated hL hz hγ hk ht hbox hr (d := -axisIndex i)
        (by simp [norm_smul,abs_of_pos hγ]) x
  · intro z
    simpa only [inv_pow] using sampled_bound z hs hm

def annularSample (P : Plane → ℝ) (b : ℝ) (N : ℕ) : Grid N → ℝ :=
  annularWeight P (annulus b (mesh N))

theorem AnnularProfile.eventually_bounds (h : AnnularProfile P)
    (hf : RadialProfile F R) {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    (hn : Tendsto size atTop atTop) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n)))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop,
      AnnulusBounds (K n) (annularSample P b (size n)) (annulus b (mesh (size n))) D := by
  obtain ⟨B,hB,hs⟩ := sup_bound h.continuous h.box
  refine ⟨2*B, by positivity, ?_⟩
  have hb0 : 0 < b := by linarith
  have h1 := rangeParam_limit hn g hb0
  have h2 := size_range hn hg hb0 hb'
  have h3 := range_annulus_limit hn hb hb' hg
  have h4 := h.mass_half (fun n => annulusStep_pos hb (size n))
    (annulusStep_limit hn hb) (annulus_inside hn hb hb')
  filter_upwards [hk,h4,h1.eventually (gt_mem_nhds zero_lt_one),
    h2.eventually (eventually_ge_atTop (|R|+1)),
    h3.eventually (eventually_ge_atTop (2*(|R|+1)))] with n hkn hm hsmall hbox hlarge
  refine h.bounds (annulus_pos hb (mesh_pos _) (mesh_le_one _)) (range_positive hg b _)
    (hkn.supported hf) hkn.invariant ?_ ?_ hs hm
  · exact (add_le_add le_rfl (le_of_lt hsmall)).trans hbox
  · have hγ : rangeParam g b (mesh (size n)) < 1 := hsmall
    linarith

end Kawasaki
