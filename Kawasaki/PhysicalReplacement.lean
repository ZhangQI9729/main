import Kawasaki.MultiplierBounds

/-! l:ibp under the sampled model, with the sup norm of an arbitrary weight array. -/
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

theorem RadialProfile.ibp (hP : AnnularProfile P) (hf' : ContDiff ℝ ∞ P)
    (hz : 0 < ζ) (hz' : ζ < (7*b-3)/8) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ n in atTop,
      let ε := mesh (size n)
      let α := accel a b ε
      let L : ℝ := annulus b ε
      let pL := annularSample P b (size n)
      ∀ (f : Grid (size n) → Config (Grid (size n)) → ℝ) (S : ℝ),
        0 ≤ S →
        multiplierSize (K n) (β n) (m n) pL f L 2 ≤ S →
        multiplierSize (K n) (β n) (m n) pL f L 4 ≤ S →
        ∀ φ : Grid (size n) → ℝ,
        (K n).resNorm (β n) (m n) (bonds (axes _)) α ((K n).endpoint (β n) pL φ f) ≤
          ‖φ‖ * (C * S * ((L^2)⁻¹ + L*√(α / Fintype.card (Grid (size n))))) := by
  obtain ⟨hb,hb',hβ,hF⟩ := h.local_inputs hf hn ha hd hg hv hp hm hk ht
  obtain ⟨c,D,U,T,r,hu⟩ := sampled_lattice h hf hP hf' hn ha hd hg hb hb' hz hz' hk hβ hF
  refine ⟨replacementConstant 2 c g D,
    replacementConstant_nonneg (by norm_num) hu.annulus_constant,?_⟩
  filter_upwards [hu.estimates] with n he
  dsimp only
  intro f S hs h2 h4 φ
  let v := axes (size n)
  let pL := annularSample P b (size n)
  let L : ℝ := annulus b (mesh (size n))
  have hi := he.1 0
  have ha' := accel_positive ha b (size n)
  have hε := mesh_pos (size n)
  have h1 := mesh_le_one (size n)
  have hL := annulus_pos hb hε h1
  have hh := (K n).bad_mass_annulus (β n) (m n) (range_positive hg b _) hb hb'.le
    hε h1 hu.moment_order hi.high
  obtain ⟨hf₂,hf₄,hdf⟩ := multiplier_bounds (by unfold L; exact_mod_cast hL : 0 < L) h2 h4
  let ψ (x) := φ x/‖φ‖
  have hψ (x) : |ψ x| ≤ 1 := by
    by_cases h0 : φ = 0
    · simp [ψ,h0]
    unfold ψ
    rw [abs_div,abs_norm,div_le_iff₀ (norm_pos_iff.mpr h0),one_mul]
    exact norm_le_pi_norm φ x
  have hq : (K n).endpoint (β n) pL φ f = ‖φ‖ • (K n).endpoint (β n) pL ψ f := by
    have hm' (x) : ‖φ‖ * ψ x = φ x := by
      by_cases h0 : φ = 0
      · simp [ψ,h0]
      exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h0)
    funext σ
    simp only [endpoint,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,mul_sum,← mul_assoc,hm']
  rw [hq,(K n).resNorm_smul _ _ _ ha',abs_norm]
  exact mul_le_mul_of_nonneg_left ((K n).endpoint_scaled (β n) (m n) v pL ψ f ha'
    hi.thermal.temp hu.kernel_constant hg.le hb hε h1 hz.le hz'.le hi.kac hi.nonneg hi.sum
    hψ hi.sep hi.support hs hu.annulus_constant hi.upper hf₂ hf₄ hdf hh) (norm_nonneg _)

end Kawasaki

