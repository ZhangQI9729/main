import Kawasaki.EnergyNeighborhood

/-! Strong Feller property on the entire energy phase space. -/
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

def StrongFeller (κ : Kernel Phase Phase) :=
  ∀ f : Phase → ℝ, Measurable f → ∀ B : ℝ, (∀ z, ‖f z‖ ≤ B) →
    Continuous (fun x => ∫ y, f y ∂κ x)

theorem StrongFeller.events {κ : Kernel Phase Phase} (hc : StrongFeller κ) : SetFeller κ := by
  intro S hs
  have he := hc (S.indicator 1) (measurable_one.indicator hs) 1 (fun z => by
    by_cases hz : z ∈ S <;> simp [hz])
  simpa only [hit,integral_indicator_one hs] using he

theorem Evolution.strong (E : Evolution H M D ν A χ σ T) (ht : 0 < T) (hs : 0 < σ) :
    StrongFeller E.transition := by
  intro f hf B hb
  let b := max B 1
  have hp : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let g (x : Phase) := f x / b
  have hm : Measurable g := hf.div_const b
  have hg (x : Phase) : ‖g x‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,one_mul]
    exact (hb x).trans (le_max_left _ _)
  have hc : Continuous (fun x => ∫ y, g y ∂E.transition x) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [E.tv_local ht hs x hε] with y hy
    rw [Real.dist_eq]
    exact hy g hm hg
  convert hc.mul continuous_const (g := fun _ => b) using 1
  ext1 x
  dsimp only [g,Pi.mul_apply]
  rw [integral_div,div_mul_cancel₀ _ hp.ne']

theorem Family.strong (F : Family H M D ν A χ σ) (hs : 0 < σ) {δ : ℝ≥0} (hδ : 0 < δ) :
    StrongFeller (F.kernel δ) := (F.atTime δ _).strong hδ hs

end Kawasaki.Energy

