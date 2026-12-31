import Kawasaki.ContinuousLimit
import Kawasaki.BesovCompact

/-! Compact containment of the stationary fields at any fixed time. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki

theorem positive_bound {B : ℕ → ℝ} {C : ℝ} (hc : 0 < C) (hb : ∀ᶠ n in atTop, B n ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, B n ≤ D := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  obtain ⟨A,hA⟩ := ((range N).image B).exists_le
  refine ⟨max C A,lt_max_of_lt_left hc,fun n => ?_⟩
  rcases le_or_gt N n with h|h
  · exact le_max_of_le_left (hN n h)
  exact le_max_of_le_right (hA _ (mem_image_of_mem _ (mem_range.mpr h)))

namespace Equilibrium
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {s b a d : ℝ} {ha : 0 < a}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}

theorem static_tight (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b))
    (hs : 0 < s) (t : ℝ) :
    TightFamily μ (fun n w => extendField H (-s) ((K n).gridX d b (X n t w))) := by
  intro ε hε
  obtain ⟨C,hc,he⟩ := hX _ (half_pos hs) 1
  simp only [pow_one] at he
  obtain ⟨D,hd,hD⟩ := positive_bound hc he
  have hh : -s < -(s/2) := by linarith
  refine ⟨_,compact_embedding H hh (D/ε),fun n => ?_⟩
  let F (σ) := ‖extendField H (-(s/2)) ((K n).gridX d b σ)‖
  have hb := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (μ n) fun w => show 0 ≤ F (X n t w) from norm_nonneg _)
    ((hx n).chain.integrable_eval t F) (D/ε)
  rw [(hx n).chain.marginal t F] at hb
  have hp : 0 < D/ε := by positivity
  have hu : (μ n).real {w | D/ε ≤ F (X n t w)} ≤ ε :=
    le_of_mul_le_mul_left ((hb.trans (hD n)).trans_eq (div_mul_cancel₀ D hε.ne').symm) hp
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hu
  intro w hw
  change D/ε ≤ F (X n t w)
  apply le_of_not_gt
  intro hw'
  apply hw
  change BesovBound ρ (-(s/2)) (coeff H (-s) (extendField H (-s) ((K n).gridX d b (X n t w)))) (D/ε)
  have heq (f : Grid (size n) → ℝ) :
      coeff H (-s) (extendField H (-s) f) = coeff H (-(s/2)) (extendField H (-(s/2)) f) :=
    funext fun k => by rw [extendField_coeff,extendField_coeff]
  rw [heq]
  exact (little_bound _ _ _).mono hw'.le

end Equilibrium
end Kawasaki
