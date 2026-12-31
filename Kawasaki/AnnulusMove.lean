import Kawasaki.AnnulusLemma

/-! l:path with an arbitrary annular displacement and all real observables. -/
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

theorem RadialProfile.moving (hP : AnnularProfile P) (hf' : ContDiff ℝ ∞ P)
    (hz : 0 < ζ) (hz' : ζ < (7*b-3)/8) :
    ∃ C, 0 < C ∧ ∀ᶠ n in atTop,
      let ε := mesh (size n)
      let α := accel a b ε
      let γ := rangeParam g b ε
      let L := annulus b ε
      let count : ℝ := Fintype.card (Grid (size n))
      ∀ z, annularSample P b (size n) z ≠ 0 → ∀ f : Config (Grid (size n)) → ℝ,
        (∑ x, ∑ σ, (K n).goodWeight (β n) (m n) (γ * ε^(-ζ)) σ *
          (f (exch x (x+z) σ)-f σ)^2)/count ≤
          C * (L:ℝ)^2 * (α/count) * (K n).form (β n) (m n) (bonds (axes _)) α f := by
  obtain ⟨hb,hb',hβ,hF⟩ := h.local_inputs hf hn ha hd hg hv hp hm hk ht
  obtain ⟨c,D,U,T,r,hu⟩ := sampled_lattice h hf hP hf' hn ha hd hg hb hb' hz hz' hk hβ hF
  refine ⟨115200 * Kac.factor 2 (c * g^2) g 96,
    mul_pos (by norm_num) (factor_pos _ _ _ _),?_⟩
  filter_upwards [hu.estimates] with n he
  dsimp only
  intro z hZ f
  have hi := he.1 0
  obtain ⟨i,j,hi',hj,rfl⟩ := hi.support z hZ
  exact (K n).moving_particle_scaled (β n) (m n) _ (accel_positive ha b _)
    hi.thermal.temp hu.kernel_constant hg.le hb (mesh_pos _) (mesh_le_one _)
      hz.le hz'.le hi.kac hi' hj f

end Kawasaki

