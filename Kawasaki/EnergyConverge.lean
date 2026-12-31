import Kawasaki.EnergyThin

/-! Almost sure terminal convergence on the localized event. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction
variable {δ R ε : ℝ}
namespace Evolution
variable (E : Evolution H M D ν A χ σ T)

theorem near (hT : 0 < T) (hσ : 0 < σ) (hR : 0 < R)
    (hx : ∀ᵐ w ∂E.Q, E.G.validKey x w) (hy : ∀ᵐ w ∂E.Q, E.G.validKey y w)
    (hl : ‖x‖^2 ≤ L) (hl' : ‖y‖^2 ≤ L) (ha : T*R^2 ≤ L)
    (hm : exp (pairCost E.G.C ν χ K L)*(‖x-y‖/T)^2 < R^2) :
    ∃ S : ℕ → Schedule E.Q σ R ⟨T,E.G.ht,le_rfl⟩, ∀ᵐ w ∂E.Q, w ∈ E.safe K →
      Tendsto (fun n => E.finish y ((S n).apply w)) atTop (𝓝 (E.finish x w)) := by
  choose S hS using fun k => E.couple hT hσ (mesh_pos k) hR hx hy hl hl' ha hm
  let D (k n : ℕ) := E.safe K ∩
    {w | R*mesh k ≤ dist (E.finish x w) (E.finish y ((S k n).apply w))}
  have hd (k n) : MeasurableSet (D k n) :=
    (E.safe_meas K).inter (measurableSet_le measurable_const
      ((E.finish_meas x).dist ((E.finish_meas y).comp (S k n).meas)))
  have he (k) : ∀ᵐ w ∂E.Q, ∀ᶠ n in atTop, w ∉ D k n := by
    filter_upwards [hS k] with w hw
    by_cases hg : w ∈ E.safe K
    · exact (hw hg).mono fun _ hn hm => hn.not_ge hm.2
    · exact Eventually.of_forall fun _ hm => hg hm.1
  obtain ⟨ψ,hψ⟩ := thin_events hd he
  refine ⟨fun k => S k (ψ k),?_⟩
  filter_upwards [hψ] with w hw hg
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := mesh_limit.const_mul R
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hw] with k hk
  rw [dist_comm]
  exact le_of_not_ge fun h => hk ⟨hg,h⟩

end Evolution

end Kawasaki.Energy

