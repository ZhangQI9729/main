import Kawasaki.NoiseUniform

/-! The all-time Lᵖ estimate on each stable Gaussian grid. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β θ : ℕ → ℝ} {a b d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}
    {ρ : Plane → ℝ}
    (H : Cutoff ρ) (hb : 1/2 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) (hA : A < 4*π^2*(moment2 F / (4*a*g^2)))
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hx : ∀ n, Chain ((K n).auxStationary (β n) (fluct_pos hd b (size n)).le
      (m n) (hv n) (hp n)) (μ n) (X n))
include h hf hn ha hg hd H hb hb' hk ht hA hm hx

theorem stable_noise_uniform {s q : ℝ} (hs : 0 < s) (hq : 1 ≤ q) :
    let G n t w := gn ρ (-s) (noise (K n) (amplitude d b (mesh (size n)))
      (observed (K n) (β n) (β n) (fluctScale d b (mesh (size n)))
        (amplitude d b (mesh (size n))) (X n) t w))
    let valid n := Stable (K n) (fluctScale d b (mesh (size n))) (β n)
    (∀ᶠ n in atTop, valid n) ∧
      ∃ C, 0 < C ∧ ∀ n, valid n → ∀ t, AllLp (μ n) (G n t) ∧
        lpNorm (G n t) (ENNReal.ofReal q) (μ n) ≤ C := by
  have hβ := stable_parameters (mesh_tendsto.comp hn) (fun _ => mesh_pos _) ha hb' ht
  obtain ⟨_,_,_,_,hf'⟩ := h.auxiliary_scale hf hn ha hg hd (by linarith) hb' hk ht hA hm hβ
  obtain ⟨C,hC,he⟩ := h.stable_noise hf hn ha hg hd H hb hb' hk ht hA hm hx hs hq
  let f n := (fun z => gn ρ (-s) z) ∘ noise (K n) (amplitude d b (mesh (size n)))
  have hm' (n) : Continuous (f n) := (gn_cont _ _ _).comp (noise_cont _ _)
  exact ⟨hf'.mono fun _ h' => h'.stable,uniform_lp (hd := hd) hx hm' (θ := β)
    (ENNReal.ofReal q) hC (he.mono fun _ hi => hi 0)⟩

end Kawasaki.RadialProfile

