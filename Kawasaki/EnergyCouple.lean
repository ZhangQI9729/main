import Kawasaki.EnergyMeeting

/-! Couplings on the countable dense set of initial points. -/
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

def safe (K : ℝ) := E.G.good (E.N.pt 0) K

theorem finish_eq (hw : E.N.Works E.G w) (hx : E.G.validKey x w) :
    E.finish x w = E.G.atReal x w T := by
  unfold finish Chart.last
  rw [E.G.flow_eq E.N hw hx,E.G.trace_eq]
  rfl

theorem couple (hT : 0 < T) (hσ : 0 < σ) (hδ : 0 < δ) (hR : 0 < R)
    (hx : ∀ᵐ w ∂E.Q, E.G.validKey x w) (hy : ∀ᵐ w ∂E.Q, E.G.validKey y w)
    (hl : ‖x‖^2 ≤ L) (hl' : ‖y‖^2 ≤ L) (ha : T*R^2 ≤ L)
    (hm : exp (pairCost E.G.C ν χ K L)*(‖x-y‖/T)^2 < R^2) :
    ∃ S : ℕ → Schedule E.Q σ R ⟨T,E.G.ht,le_rfl⟩, ∀ᵐ w ∂E.Q, w ∈ E.safe K →
      ∀ᶠ n in atTop, dist (E.finish x w) (E.finish y ((S n).apply w)) < R*δ := by
  choose S hS using E.G.feedback E.wiener hσ hx hy hR (gain T δ)
  have hv (n : ℕ) : ∀ᵐ w ∂E.Q, E.N.Works E.G ((S n).apply w) ∧ E.G.validKey y ((S n).apply w) :=
    ae_of_ae_map (S n).meas.aemeasurable ((S n).ac.ae_le (E.works.and hy))
  refine ⟨S,?_⟩
  filter_upwards [E.works,hx,ae_all_iff.mpr hv,ae_all_iff.mpr hS] with w hw hwx hvw hsw
  intro hg
  filter_upwards [E.G.meeting hT hδ hR S hg hwx (fun n => (hvw n).2) hl hl' ha hm hsw] with n hn
  rw [E.finish_eq hw hwx,E.finish_eq (hvw n).1 (hvw n).2,dist_eq_norm]
  exact hn

end Evolution

end Kawasaki.Energy

