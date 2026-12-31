import Kawasaki.BracketLimit
import Kawasaki.SampledDrift

/-! A stationary nearest-neighbor realization and a transfer lemma
from vanishing dual norm to convergence of additive functionals. -/
open MeasureTheory Finset Real Filter
open scoped Topology
noncomputable section
namespace Kawasaki
open Kac JumpSystem
variable {N : ℕ} {a b T : ℝ} {ha : 0 < a}

structure Equilibrium (K : Kac (Grid N)) (β : ℝ) (m : ℤ) (ha : 0 < a) (b : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℝ → Ω → Config (Grid N)) : Prop where
  valid : |m| ≤ (Fintype.card (Grid N) : ℤ)
  parity : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]
  chain : Chain (K.heatStationary β (bonds (axes N)) (accel_positive ha b N)
    m valid parity) μ X

theorem equilibrium_exists (K : Kac (Grid N)) (β : ℝ) (m : ℤ) (ha : 0 < a) (b : ℝ)
    (hm : |m| ≤ (Fintype.card (Grid N) : ℤ))
    (hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → Config (Grid N)),
      IsProbabilityMeasure μ ∧ Equilibrium K β m ha b μ X := by
  obtain ⟨Ω,mΩ,μ,X,hμ,h⟩ := chain_exists (K.heatStationary β (bonds (axes N))
    (accel_positive ha b N) m hm hp)
  exact ⟨Ω,mΩ,μ,X,hμ,hm,hp,h⟩

theorem peak_congr {Ω : Type*} {M L : ℝ → Ω → ℝ} {u v : ℝ} {w : Ω}
    (h : ∀ r ∈ Set.Icc u v, M r w = L r w) : peak M u v w = peak L u v w := by
  unfold peak
  exact iSup_congr fun r => congrArg abs (h r r.property)

namespace Equilibrium
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {β : ℕ → ℝ} {m : ℕ → ℤ} {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    (h : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
include h

theorem additive_limit (hT : 0 ≤ T)
    {F : ∀ n, Config (Grid (size n)) → ℝ}
    (hf : Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n))) (F n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, peak (occupation (X n) (F n) 0) 0 T w ^ 2 ∂μ n) atTop (𝓝 0) := by
  have he := (hf.pow 2).const_mul (2*T^2+256*T)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) he
  simpa only [sub_zero] using kipnis_varadhan (h n).chain hT (F n)

theorem compensator_limit (hT : 0 ≤ T)
    {F G : ∀ n, Config (Grid (size n)) → ℝ} {c : ℝ}
    (hf : Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n))) (fun σ =>
        ((K n).gridHeat (β n) ha b).bracket (F n) (G n) σ - c)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, peak (fun t w =>
      ((K n).gridHeat (β n) ha b).compensator (X n) (F n) (G n) 0 t w - t*c) 0 T w ^ 2 ∂μ n)
      atTop (𝓝 0) := by
  apply (additive_limit h hT hf).congr'
  refine Eventually.of_forall fun n => integral_congr_ae (Eventually.of_forall fun w => ?_)
  apply congrArg (fun x : ℝ => x^2)
  apply peak_congr
  intro r hr
  dsimp only [compensator,occupation]
  rw [max_eq_right hr.1,intervalIntegral.integral_sub
    ((h n).chain.time_integrable _ 0 r w) intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero]

end Equilibrium
end Kawasaki
