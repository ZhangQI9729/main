import Kawasaki.LocalMaxima

/-! l:ann on sampled lattices with arbitrary losses and all real p ≥ 1. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
open Kac
variable {F P ρ : Plane → ℝ} {g b a d R A M ζ : ℝ}
  {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
  (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
  (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
  (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
  (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
  (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
  (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A)
include h hf hn ha hd hg hv hp hm hk ht

theorem RadialProfile.ann {p : ℝ} (hP : AnnularProfile P) (hf' : ContDiff ℝ ∞ P)
    (hp' : 1 ≤ p) (hz : 0 < ζ) :
    ∃ C, 0 < C ∧ ∀ᶠ n in atTop,
      let ε := mesh (size n)
      let γ := rangeParam g b ε
      let pL := annularSample P b (size n)
      thermalNorm (K n) pL (β n) (m n) p γ (annularError g b ε) ≤ C * γ * ε^(-ζ) ∧
      ∀ (σ : Config (Grid (size n))) x y z,
        |(K n).barEta pL (β n) (exch y z σ) x - (K n).barEta pL (β n) σ x| +
        |avg pL ((K n).damp (β n) (exch y z σ)) x - avg pL ((K n).damp (β n) σ) x| ≤
          C*((annulus b ε : ℝ)^2)⁻¹ := by
  obtain ⟨hb,hb',hβ,hF⟩ := h.local_inputs hf hn ha hd hg hv hp hm hk ht
  obtain ⟨T,hT,he⟩ := h.thermal hf hP hf' hn hg hb hb' (half_pos hz) hk hβ
  obtain ⟨B,hB,hu⟩ := hF.majorant hz hT ⌈p⌉₊
  obtain ⟨D,hD,hd⟩ := hP.eventually_bounds h hn hg hb hb' hk
  let C := 5*(1+B)^p⁻¹
  let E := 24*D/lower 2+12*D
  refine ⟨max C E,lt_of_lt_of_le (by unfold C; positivity) (le_max_left _ _),?_⟩
  filter_upwards [hu,hd,he] with n hW hA hU
  have hε := mesh_pos (size n)
  have hγ := range_positive hg b (size n)
  have hv := annularError_pos hg hb hε (mesh_le_one _)
  constructor
  · exact (thermal_norm_le hU (zero_lt_one.trans_le hp') (Nat.le_ceil p)
      (by positivity) hγ hv hW).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ.le) (by positivity))
  intro σ x y z
  have ht' := (hU 0).temp
  let U := ((annulus b (mesh (size n)) : ℝ)^2)⁻¹
  have h' : D*U*((1+|β n|)*4) ≤ 12*D*U := by
    have hh : (1+|β n|)*4 ≤ 12 := by linarith
    exact (mul_le_mul_of_nonneg_left hh (by unfold U; positivity)).trans_eq (by ring)
  refine le_trans (add_le_add ((K n).barEta_variation _ _ hA.nonneg hA.mass hA.upper σ x y z)
    ((K n).avg_damp_variation _ _ hA.nonneg hA.upper σ x y z)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right C E) (by positivity))
  have hl := lower_pos 2
  have hd' := div_le_div₀ (by unfold U; positivity)
    (mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ 2 by norm_num)) hl (lower_uniform _ ht')
  exact (add_le_add hd' h').trans_eq (by unfold E U; ring)

end Kawasaki

