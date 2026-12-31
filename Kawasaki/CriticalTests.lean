import Kawasaki.RemainderLp

/-! p:wick with the iterated limsup, for every power through degree three. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
variable (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
include h hf hn ha hg hd hm hk hβ hv hp

theorem wick_tests {ρ : Plane → ℝ} (H : Cutoff ρ) {q : ℕ} (hq : q ≤ 3)
    (s : Finset Frequency) (z : Spectrum) :
    let D := wickScale a d (moment2 F / (4*a*g^2))
    Tendsto (fun J => limsup (fun n => ∑ σ, (K n).gibbs (β n) (m n) σ *
      |gridPair (mesh (size n))
        ((K n).wickError ρ D d (1/2) ((K n).counterterm d (1/2)) q J σ)
        (gridPoly (size n) s z)|) atTop) atTop (𝓝 0) := by
  intro D
  have he := (h.critical_preparation hf H hn ha hd hg hm hk hβ hv hp).2 q hq
  have hl := WickApproximation.pair hn he.2.first s z
  exact iter_limsup (u := fun i => ∑ σ, (K i.2).gibbs (β i.2) (m i.2) σ *
      |gridPair (mesh (size i.2))
        ((K i.2).wickError ρ D d (1/2) ((K i.2).counterterm d (1/2)) q i.1 σ)
        (gridPoly (size i.2) s z)|)
    (fun _ => sum_nonneg fun _ _ => mul_nonneg ((K _).gibbs_nonneg _ _ _) (abs_nonneg _))
    (fun _ hε => eventually_curry_iff.mp (hl.eventually (ge_mem_nhds hε)))

end Kawasaki.RadialProfile

