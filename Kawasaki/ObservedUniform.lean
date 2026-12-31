import Kawasaki.ObservedStationary

/-! Uniform bounds at all times on every lattice with positive response rates. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β θ : ℕ → ℝ} {b d : ℝ} {m : ℕ → ℤ}
  {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
  {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
  {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}
  {hd : 0 < d}
  (hx : ∀ n, Chain ((K n).auxStationary (β n) (fluct_pos hd b (size n)).le
    (m n) (hv n) (hp n)) (μ n) (X n))

def measurements (K : ∀ n, Kac (Grid (size n))) (β θ : ℕ → ℝ) (d b : ℝ)
    (X : ∀ n, ℝ → Ω n → Config (Grid (size n)))
    (G : ∀ n, State (size n) → ℝ) (n : ℕ) (t : ℝ) (w : Ω n) :=
  G n (observed (K n) (β n) (θ n) (fluctScale d b (mesh (size n)))
    (amplitude d b (mesh (size n))) (X n) t w)

variable {G : ∀ n, State (size n) → ℝ} {C : ℝ}
  (hg : ∀ n, Continuous (G n))

include hx hg

theorem uniform_integral (hC : 0 < C)
    (he : ∀ᶠ n in atTop, (∫ w, measurements K β θ d b X G n 0 w ∂μ n) ≤ C) :
    ∃ L, 0 < L ∧ ∀ n, Stable (K n) (fluctScale d b (mesh (size n))) (θ n) →
      ∀ t, AllLp (μ n) (measurements K β θ d b X G n t) ∧
        (∫ w, measurements K β θ d b X G n t w ∂μ n) ≤ L := by
  obtain ⟨L,hL,hl⟩ := all_of_tail hC he
  refine ⟨L,hL,fun n hs t => ⟨observed_mem (hx n) hs _ _ (hg n),le_trans (le_of_eq ?_) (hl n)⟩⟩
  let δ := amplitude d b (mesh (size n))
  have ht := observed_stationary (hx n) (θ n) δ t
  have h0 := observed_stationary (hx n) (θ n) δ 0
  unfold measurements
  rw [← integral_map ht.1.aemeasurable (hg n).aestronglyMeasurable,
    ← integral_map h0.1.aemeasurable (hg n).aestronglyMeasurable,ht.2]

theorem uniform_lp (p : ℝ≥0∞) (hC : 0 < C)
    (he : ∀ᶠ n in atTop, lpNorm (measurements K β θ d b X G n 0) p (μ n) ≤ C) :
    ∃ L, 0 < L ∧ ∀ n, Stable (K n) (fluctScale d b (mesh (size n))) (θ n) →
      ∀ t, AllLp (μ n) (measurements K β θ d b X G n t) ∧
        lpNorm (measurements K β θ d b X G n t) p (μ n) ≤ L := by
  obtain ⟨L,hL,hl⟩ := all_of_tail hC he
  refine ⟨L,hL,fun n hs t => ⟨observed_mem (hx n) hs _ _ (hg n),le_trans (le_of_eq ?_) (hl n)⟩⟩
  let δ := amplitude d b (mesh (size n))
  have ht := observed_stationary (hx n) (θ n) δ t
  have h0 := observed_stationary (hx n) (θ n) δ 0
  unfold measurements
  rw [lp_map ht.1 (hg n) p,lp_map h0.1 (hg n) p,ht.2]

end Kawasaki.Auxiliary

