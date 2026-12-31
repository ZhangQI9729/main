import Kawasaki.RadiusResidual

/-! Canonical mean of the radius-dependent drift residual. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
open Finset
variable {D : ℝ} {j : ℕ}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}

theorem radius_residual_mean (hn : Tendsto size atTop atTop)
    (H : Cutoff ρ) (ν A : ℝ) (S : Finset Frequency) (z : Spectrum) (sharp : Bool)
    (h : χ = 0 ∨ RealLatticeWick H K (fun n => (K n).canonical (β n) (m n) (hv n) (hp n)) D d b) :
    Tendsto (fun i : ℝ × ℕ => ∑ σ, (K i.2).gibbs (β i.2) (m i.2) σ *
      |(K i.2).radiusResidual ρ D d b ν A χ S z sharp i.1 σ|) (atTop.curry atTop) (𝓝 0) := by
  have ht : Tendsto (fun i : ℝ × ℕ => |χ| * ∑ σ, (K i.2).gibbs (β i.2) (m i.2) σ *
      |gridPair (mesh (size i.2)) ((K i.2).radiusError ρ D d b 3 sharp i.1 σ)
        (gridPoly (size i.2) S (lapCoeff z))|) (atTop.curry atTop) (𝓝 0) := by
    rcases h with rfl|h
    · simp only [abs_zero,zero_mul]
      exact tendsto_const_nhds
    simpa only [mul_zero] using (h.pair hn le_rfl sharp S (lapCoeff z)).const_mul |χ|
  apply ht.congr'
  rw [EventuallyEq,eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 0] with J hJ
  filter_upwards [box_eventually hn S,hn.eventually (eventually_ge_atTop (3*⌈2*J⌉₊))] with n hs hN
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [(K n).radius_residual H D d b ν A χ hs _ sharp hJ hN,abs_mul,mul_left_comm |χ|]

end Kawasaki

