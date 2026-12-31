import Kawasaki.Ensemble

/-! Pass from the sampled physical parameters and admissible sectors
to a joint law. Only eventual estimates are needed along a grid sequence. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh Chaos
open scoped ContDiff
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}

theorem choose_laws {V : ∀ n, Measure (State (size n)) → Prop}
    (he : ∀ᶠ n in atTop, ∃ P, IsProbabilityMeasure P ∧ V n P) :
    ∃ P : ∀ n, Measure (State (size n)), (∀ n, IsProbabilityMeasure (P n)) ∧
      ∀ᶠ n in atTop, V n (P n) := by
  classical
  let L (n : ℕ) := ∃ P, IsProbabilityMeasure P ∧ V n P
  have hx (n : ℕ) : ∃ P, IsProbabilityMeasure P ∧ (L n → V n P) := by
    by_cases h : L n
    · obtain ⟨P,hP,hV⟩ := h
      exact ⟨P,hP,fun _ => hV⟩
    · exact ⟨Measure.dirac default,inferInstance,fun e => (h e).elim⟩
  choose P hP hV using hx
  exact ⟨P,hP,he.mono hV⟩

theorem sampled_ensemble
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
    {G : ∀ size : ℕ → ℕ, (∀ n, Kac (Grid (size n))) → (ℕ → ℝ) → (ℕ → ℤ) → ℝ → ℝ → Prop}
    (he : ∀ S : Ensemble, G S.size S.K S.β S.m S.d S.κ) :
    G size K β m d (wickScale a d (moment2 F / (4*a*g^2))) := by
  obtain ⟨c,B,hc,hB,hs⟩ := h.critical_scale hf hn ha hg hd hm hk hβ
  obtain ⟨L,hL,hu⟩ := h.smoothing hf hn hg hd (by norm_num) (by norm_num) hk hc
    (hs.mono fun _ h' => h'.decay)
  obtain ⟨P,hP,hl⟩ := choose_laws (V := fun n => Rough (K n) (β n)
    (fluctScale d (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n))) (m n)
    B (d^4) (2*a*d^2*A)) (hs.mono fun n h' => h'.rough_exists (hv n) (hp n))
  exact he (@Ensemble.mk size K β m d c B (2*a*d^2*A) L _ P hP hn hd hc hB hL hs hl hu
    (fun {_} H _ hJ => cutVar_limit h hf hn ha hg hd hk H hJ))

end Kawasaki.Auxiliary
