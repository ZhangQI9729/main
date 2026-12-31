import Kawasaki.AuxRadius
import Kawasaki.Preparation
import Kawasaki.RadiusCauchy
import Kawasaki.GibbsGap

/-! The second estimate of l:noise for smooth and sharp real cutoff radii on each original auxiliary chain. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem

variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hx : ∀ n, Chain ((K n).auxStationary (β n) (fluct_pos hd (1/2) (size n)).le
      (m n) (hv n) (hp n)) (μ n) (X n))
include h hf hn ha hg hd hm hk hβ hx

open Chaos

theorem critical_radius {ρ : Plane → ℝ} (H : Cutoff ρ) (sharp : Bool) {s p : ℝ} {q : ℕ}
    (hs : 0 < s) (hq : q ≤ 3) (hp' : 1 ≤ p) {r : ℕ → ℝ} (hr : unitRadii r)
    (T : ℕ × ℕ → ℝ) :
    Tendsto (fun i : ℕ × ℕ => lpNorm (fun w =>
      let z := criticalZ (K i.2) (β i.2) d (X i.2) (T i) w
      gn ρ (-s) (wick ((K i.2).counterterm d (1/2)) q z -
        gridPowerAt ρ (wickScale a d (moment2 F / (4*a*g^2))) q sharp (r i.1) z))
      (ENNReal.ofReal p) (μ i.2)) iter (𝓝 0) := by
  obtain ⟨P,hu,hl⟩ := h.observed_ensemble hf hn ha hg hd hm hk hβ hx
    (G := fun size K _ _ d κ P =>
      let Z n := noise (K n) (amplitude d (1/2) (mesh (size n)))
      let W n w := wick ((K n).counterterm d (1/2)) q (Z n w)
      0 < κ → Tendsto (fun i : ℕ × ℕ => lpNorm (fun w => gn ρ (-s) (W i.2 w -
        gridPowerAt ρ κ q sharp (r i.1) (Z i.2 w)))
        (ENNReal.ofReal p) (P i.2)) iter (𝓝 0))
    (fun S hκ => by
      have hw := S.radius_auxwick H hκ hs hq hr sharp hp'
      simp only [Ensemble.W,Ensemble.C,Ensemble.Z,Ensemble.δ,Ensemble.joint] at hw
      exact hw)
  let Z n := noise (K n) (amplitude d (1/2) (mesh (size n)))
  let W n w := wick ((K n).counterterm d (1/2)) q (Z n w)
  have hc n : Continuous (W n) :=
    (continuous_pi fun x => (hermite_continuous _ q).comp (continuous_apply x)).comp
      (noise_cont _ _)
  have hκ := Wick.scale_pos ha hd
    (h.diffusion_positive hf hn ha hg hd (by norm_num : (0:ℝ)<1/2) (by norm_num) hk)
  apply (hu hκ).congr'
  filter_upwards [iter_snd.eventually hl] with i hi
  have hv := lp_map (μ := μ i.2) (hi (T i)).1 ((gn_cont ρ (-s) _).comp ((hc i.2).sub
    ((grid_power_continuous ρ sharp (wickScale a d (moment2 F / (4*a*g^2))) (r i.1) _ q).comp
      (noise_cont (K i.2) (amplitude d (1/2) (mesh (size i.2))))))) (ENNReal.ofReal p)
  rw [(hi (T i)).2] at hv
  exact hv.symm

theorem auxwick_real {ρ : Plane → ℝ} (H : Cutoff ρ) (sharp : Bool) {s p : ℝ} {q : ℕ}
    (hs : 0 < s) (hq : q ≤ 3) (hp' : 1 ≤ p) (T : ℝ × ℕ → ℝ) :
    Tendsto (fun J => limsup (fun n => lpNorm (fun w =>
      let z := criticalZ (K n) (β n) d (X n) (T (J,n)) w
      gn ρ (-s) (wick ((K n).counterterm d (1/2)) q z -
        gridPowerAt ρ (wickScale a d (moment2 F / (4*a*g^2))) q sharp J z))
        (ENNReal.ofReal p) (μ n)) atTop) atTop (𝓝 0) := by
  apply tendsto_of_unitRadii
  intro r hr
  have he := h.critical_radius hf hn ha hg hd hm hk hβ hx H sharp hs hq hp' hr (fun i => T (r i.1,i.2))
  exact Kawasaki.iter_limsup (u := fun i => lpNorm (fun w =>
      let z := criticalZ (K i.2) (β i.2) d (X i.2) (T (r i.1,i.2)) w
      gn ρ (-s) (wick ((K i.2).counterterm d (1/2)) q z -
        gridPowerAt ρ (wickScale a d (moment2 F / (4*a*g^2))) q sharp (r i.1) z))
        (ENNReal.ofReal p) (μ i.2)) (fun _ => lpNorm_nonneg)
    (fun _ hε => eventually_curry_iff.mp (he.eventually (ge_mem_nhds hε)))

end Kawasaki.RadialProfile

