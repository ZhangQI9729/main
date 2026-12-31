import Kawasaki.StaticPairing

/-! §6, p:renormalized-drift, with all the deterministic kernel bounds,
annulus estimates and the counterterm proved internally. The only estimates
on random fields here are explicit instances of e:prep0. -/
open Filter Finset
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {F P ρ : Plane → ℝ} {hρ : Cutoff ρ} {g b a d R A : ℝ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (ha : AnnularProfile P)
    (hp : ContDiff ℝ ∞ P) (hn : Tendsto size atTop atTop)
    (ha₀ : 0 < a) (hd₀ : 0 < d) (hg : 0 < g)
include h hf ha hp hn ha₀ hd₀ hg

theorem sampled_critical_drift
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hx : extendedMoments hρ size K β m (fun n => (K n).gridX d (1/2)))
    (hw : extendedMoments hρ size K β m
      (fun n => (K n).gridWick d (1/2) ((K n).counterterm d (1/2)) 3))
    (S : Finset Frequency) (z : Spectrum) :
    Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a (1/2) (mesh (size n)))
      (renormalizedError (K n) (β n) a d (1/2) ((K n).counterterm d (1/2))
        (moment2 F / (4*a*g^2)) A (d^2/(6*a)) S z)) atTop (𝓝 0) := by
  have hb : 0 < (1:ℝ)/2 := by norm_num
  have hb' : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨ζ,hz,hz',_⟩ := loss_choice (le_refl ((1:ℝ)/2))
  obtain ⟨L,_,hl⟩ := h.kaclog hf hn hg hd₀ hb hb' hk
  obtain ⟨_,_,_,_,_,hu⟩ := sampled_lattice h hf ha hp hn ha₀ hd₀ hg le_rfl hb' hz hz'
    hk (critical_thermal hn hg hl hβ) (hx.maximum hg hd₀)
  obtain ⟨T,_,ht⟩ := hx.waves hn S z
  obtain ⟨U,_,hu'⟩ := hw.waves hn S z
  refine hu.critical_drift (T := max T U) (h.low hn ha₀ hg hb hb' hk S) hl hβ ?_
  filter_upwards [ht,hu'] with n ht' hw'
  exact ⟨fun i hi => (ht' i hi).trans (le_max_left _ _),
    fun i hi => (hw' i hi).trans (le_max_right _ _)⟩

theorem sampled_stable_drift (hb : 1/2 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hβ : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A))
    (hx : extendedMoments hρ size K β m (fun n => (K n).gridX d b))
    (S : Finset Frequency) (z : Spectrum) :
    Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n)))
      (renormalizedError (K n) (β n) a d b 0 (moment2 F / (4*a*g^2)) A 0 S z))
      atTop (𝓝 0) := by
  obtain ⟨ζ,hz,hz',hs⟩ := loss_choice hb.le
  obtain ⟨_,_,_,_,_,hu⟩ := sampled_lattice h hf ha hp hn ha₀ hd₀ hg hb.le hb' hz hz' hk
    (stable_thermal hn hg ha₀ hb.le hb' hβ) (hx.maximum hg hd₀)
  obtain ⟨T,_,ht⟩ := hx.waves hn S z
  exact hu.stable_drift (T := T) (h.low hn ha₀ hg (by linarith) hb' hk S) (hs hb) hβ ht

end Kawasaki
