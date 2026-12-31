import Kawasaki.ObservedEnsemble

/-! l:noise both parts on the original critical chain. The time can
even vary with the grid and the cutoff in the second assertion. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem

def criticalZ {N : ℕ} {Ω : Type} (K : Kac (Grid N)) (β d : ℝ)
    (X : ℝ → Ω → Config (Grid N)) (t : ℝ) (w : Ω) :=
  noise K (amplitude d (1/2) (mesh N)) (observed K β 1 (fluctScale d (1/2) (mesh N))
    (amplitude d (1/2) (mesh N)) X t w)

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

theorem critical_noise {ρ : Plane → ℝ} (H : Cutoff ρ) {s p : ℝ} {q : ℕ}
    (hs : 0 < s) (hq : q ≤ 3) (hp' : 1 ≤ p) :
    (∃ C, 0 < C ∧ ∀ᶠ n in atTop, ∀ t : ℝ,
      lpNorm (fun w => gn ρ (-s) (wick ((K n).counterterm d (1/2)) q
        (criticalZ (K n) (β n) d (X n) t w))) (ENNReal.ofReal p) (μ n) ≤ C) ∧
    (∀ T : ℕ × ℕ → ℝ, Tendsto (fun i : ℕ × ℕ => lpNorm (fun w =>
      let z := criticalZ (K i.2) (β i.2) d (X i.2) (T i) w
      gn ρ (-s) (wick ((K i.2).counterterm d (1/2)) q z -
        gridCutWick ρ q i.1 (smoothVariance ρ (wickScale a d (moment2 F / (4*a*g^2))) i.1) z))
      (ENNReal.ofReal p) (μ i.2)) iter (𝓝 0)) := by
  obtain ⟨P,⟨⟨C,hC,he⟩,hu⟩,hl⟩ := h.observed_ensemble hf hn ha hg hd hm hk hβ hx
    (G := fun size K _ _ d κ P =>
      let Z n := noise (K n) (amplitude d (1/2) (mesh (size n)))
      let W n w := wick ((K n).counterterm d (1/2)) q (Z n w)
      (∃ C, 0 < C ∧ ∀ᶠ n in atTop,
        lpNorm (fun w => gn ρ (-s) (W n w)) (ENNReal.ofReal p) (P n) ≤ C) ∧
      Tendsto (fun i : ℕ × ℕ => lpNorm (fun w => gn ρ (-s) (W i.2 w -
        gridCutWick ρ q i.1 (smoothVariance ρ κ i.1) (Z i.2 w)))
        (ENNReal.ofReal p) (P i.2)) iter (𝓝 0))
    (fun S => by
      have hw := S.auxwick H hs hq hp'
      have hq' := S.noise_lp H hs hq hp'
      simp only [Ensemble.W,Ensemble.cutW,Ensemble.C,Ensemble.Z,Ensemble.δ,Ensemble.joint] at hw hq'
      exact ⟨hq',hw⟩)
  let Z n := noise (K n) (amplitude d (1/2) (mesh (size n)))
  let W n w := wick ((K n).counterterm d (1/2)) q (Z n w)
  have hc n : Continuous (W n) :=
    (continuous_pi fun x => (hermite_continuous _ q).comp (continuous_apply x)).comp
      (noise_cont _ _)
  constructor
  · refine ⟨C,hC,?_⟩
    filter_upwards [he,hl] with n hn' hl' t
    have hv := lp_map (μ := μ n) (hl' t).1 ((gn_cont ρ (-s) _).comp (hc n)) (ENNReal.ofReal p)
    rw [(hl' t).2] at hv
    exact hv.trans_le hn'
  intro T
  apply hu.congr'
  filter_upwards [iter_snd.eventually hl] with i hi
  have hv := lp_map (μ := μ i.2) (hi (T i)).1 ((gn_cont ρ (-s) _).comp ((hc i.2).sub
    ((grid_cut_continuous ρ _ i.1 q (smoothVariance ρ
      (wickScale a d (moment2 F / (4*a*g^2))) i.1)).comp (noise_cont (K i.2) (amplitude d (1/2) (mesh (size i.2))))))) (ENNReal.ofReal p)
  rw [(hi (T i)).2] at hv
  exact hv.symm

end Kawasaki.RadialProfile
