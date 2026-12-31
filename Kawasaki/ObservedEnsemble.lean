import Kawasaki.SampledEnsemble
import Kawasaki.StableNoise

/-! Realize the single-time estimates on any stationary auxiliary spin chain. -/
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

theorem observed_ensemble
    {G : ∀ size : ℕ → ℕ, (∀ n, Kac (Grid (size n))) → (ℕ → ℝ) → (ℕ → ℤ) → ℝ → ℝ →
      (∀ n, Measure (State (size n))) → Prop}
    (he : ∀ S : Ensemble, G S.size S.K S.β S.m S.d S.κ S.P) :
    ∃ P : ∀ n, Measure (State (size n)),
      G size K β m d (wickScale a d (moment2 F / (4*a*g^2))) P ∧
      ∀ᶠ n in atTop, ∀ t : ℝ, Measurable (observed (K n) (β n) 1
        (fluctScale d (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n))) (X n) t) ∧
        (μ n).map (observed (K n) (β n) 1 (fluctScale d (1/2) (mesh (size n)))
          (amplitude d (1/2) (mesh (size n))) (X n) t) = P n := by
  obtain ⟨c,B,hc,hB,hs⟩ := h.critical_scale hf hn ha hg hd hm hk hβ
  obtain ⟨L,hL,hu⟩ := h.smoothing hf hn hg hd (by norm_num) (by norm_num) hk hc
    (hs.mono fun _ h' => h'.decay)
  let Q n := fluctScale d (1/2) (mesh (size n))
  let δ n := amplitude d (1/2) (mesh (size n))
  let O n := observed (K n) (β n) 1 (Q n) (δ n) (X n)
  have hl : ∀ᶠ n in atTop, ∃ P, IsProbabilityMeasure P ∧
      Rough (K n) (β n) (Q n) (δ n) (m n) B (d^4) (2*a*d^2*A) P ∧
      ∀ t, Measurable (O n t) ∧ (μ n).map (O n t) = P := by
    filter_upwards [hs] with n k
    have hy := driven (hx n) k.invariant k.stable (k.sector.trans_lt (by norm_num)) (δ n)
    exact ⟨_,Measure.isProbabilityMeasure_map (hy.pair 0).aemeasurable,k.rough_law (hx n),
      fun t => ⟨hy.pair t,hy.stationary t⟩⟩
  obtain ⟨P,hP,hp'⟩ := choose_laws hl
  exact ⟨P,he (@Ensemble.mk size K β m d c B (2*a*d^2*A) L _ P hP hn hd hc hB hL hs
    (hp'.mono fun _ hi => hi.1) hu (fun {_} H _ hJ => cutVar_limit h hf hn ha hg hd hk H hJ)),
    hp'.mono fun _ hi => hi.2⟩

end Kawasaki.RadialProfile
