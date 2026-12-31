import Kawasaki.CriticalGridRadius
import Kawasaki.RadiusCauchy
import Kawasaki.CanonicalLp
import Kawasaki.SampledRates

/-! The critical moment and Wick estimates use only the finite systems and their auxiliary laws. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
variable {a d : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {M A : ℝ} {F : Plane → ℝ} {g R : ℝ}

def CriticalPreparation (H : Cutoff ρ) (size : ℕ → ℕ)
    (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ) (m : ℕ → ℤ) (d κ : ℝ) :=
  extendedMoments H size K β m (fun n => (K n).gridX d (1/2)) ∧
  ∀ q : ℕ, q ≤ 3 →
    extendedMoments H size K β m (fun n => (K n).gridWick d (1/2) ((K n).counterterm d (1/2)) q) ∧
    StaticApproximation H size K β m κ d (1/2) (fun n => (K n).counterterm d (1/2)) q

theorem RadialProfile.critical_preparation
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]) :
    CriticalPreparation H size K β m d (wickScale a d (moment2 F / (4*a*g^2))) := by
  apply Auxiliary.sampled_ensemble (G := CriticalPreparation H) h hf hn ha hg hd hm hk hβ hv hp
  intro S
  have hr := S.regular H
  exact ⟨hr.prepX H,fun _ hq => ⟨hr.prep0 H hq,hr.prep1 H hq⟩⟩

theorem RadialProfile.critical_real_sums
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
    {s p : ℝ} {j : ℕ} (hs : 0 < s) (hr : 1 ≤ p) (hj : j ≤ 3)
    {r : ℕ → ℝ} (hy : Chaos.unitRadii r) (sharp : Bool) :
    let D := wickScale a d (moment2 F / (4*a*g^2))
    Tendsto (fun i : ℕ × ℕ =>
      (∑ σ, (K i.2).gibbs (β i.2) (m i.2) σ *
        ‖extendField H (-s) ((K i.2).radiusError ρ D d (1/2) j sharp (r i.1) σ)‖^p)^p⁻¹)
        Auxiliary.iter (𝓝 0) := by
  have hν := h.diffusion_positive hf hn ha hg hd (by norm_num : (0:ℝ)<1/2) (by norm_num) hk
  have hD : 0 < wickScale a d (moment2 F / (4*a*g^2)) := by unfold wickScale; positivity
  exact Auxiliary.sampled_ensemble h hf hn ha hg hd hm hk hβ hv hp
    (G := fun _ K β m d D => 0 < D → Tendsto (fun i : ℕ × ℕ =>
      (∑ σ, (K i.2).gibbs (β i.2) (m i.2) σ *
        ‖extendField H (-s) ((K i.2).radiusError ρ D d (1/2) j sharp (r i.1) σ)‖^p)^p⁻¹)
        Auxiliary.iter (𝓝 0))
    (fun S hκ => (S.regular H).radius_marginal H hκ hs hj hy sharp hr) hD

/-- Both parts of the critical estimate at fixed magnetization.  The estimates for the
field and the Wick powers hold on every lattice.  The smooth and sharp cutoffs have real radii. -/
theorem RadialProfile.critical_estimates
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]) :
    let D := wickScale a d (moment2 F / (4*a*g^2))
    let law := fun n => (K n).canonical (β n) (m n) (hv n) (hp n)
    ∀ s : ℝ, 0 < s → ∀ p : ℝ, 1 ≤ p →
    (∃ C : ℝ, 0 < C ∧ ∀ n, (∫ σ, ‖extendField H (-s) ((K n).gridX d (1/2) σ)‖^p
      ∂(law n).toMeasure) ≤ C) ∧
    ∀ j : ℕ, j ≤ 3 →
      (∃ C : ℝ, 0 < C ∧ ∀ n, (∫ σ, ‖extendField H (-s)
        ((K n).gridWick d (1/2) ((K n).counterterm d (1/2)) j σ)‖^p ∂(law n).toMeasure) ≤ C) ∧
      ∀ sharp : Bool, Tendsto (fun J : ℝ => limsup (fun n => eLpNorm
        (fun σ => extendField H (-s) ((K n).radiusError ρ D d (1/2) j sharp J σ))
        (ENNReal.ofReal p) (law n).toMeasure) atTop) atTop (𝓝 0) := by
  intro D law s hs p hr
  obtain ⟨hx,hw⟩ := h.critical_preparation hf H hn ha hd hg hm hk hβ hv hp
  constructor
  · simpa only [law,Kac.canonical_integral] using hx.uniform s hs p hr
  intro j hj
  constructor
  · simpa only [law,Kac.canonical_integral] using (hw j hj).1.uniform s hs p hr
  intro sharp
  apply Chaos.tendsto_of_unitRadii
  intro r hy
  have ht := h.critical_real_sums hf H hn ha hd hg hm hk hβ hv hp hs hr hj hy sharp
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [eventually_curry_iff.mp (he.eventually (ge_mem_nhds hε))] with i hi
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hi] with n hn'
  rwa [Kac.canonical_eLpNorm _ _ _ _ _ _ (zero_lt_one.trans_le hr)]

end Kawasaki

