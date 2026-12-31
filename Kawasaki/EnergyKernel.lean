import Kawasaki.EnergyFuture

/-! Transition kernels defined at all initial states. -/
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

def Wiener (T σ : ℝ) (Q : Measure (Noise T)) : Prop :=
  ∃ (W : Type) (m : MeasurableSpace W) (P : Measure W) (_ : IsProbabilityMeasure P)
    (𝓕 : Filtration ℝ m) (B : RealMode → ℝ → W → ℝ) (ht : 0 ≤ T),
    DiagonalBracket P 𝓕 T B (fun i => σ * rate i) ∧ Q = P.map (noisePath ht B)

theorem Wiener.law (h : Wiener T σ Q) [IsProbabilityMeasure P] (ht : 0 ≤ T)
    (hb : DiagonalBracket P 𝓕 T B (fun i => σ * rate i)) :
    P.map (noisePath ht B) = Q := by
  obtain ⟨_,_,_,_,_,_,_,he,rfl⟩ := h
  unfold noisePath
  change Measure.map (collectNoise ht ∘ _) _ = Measure.map (collectNoise ht ∘ _) _
  rw [← Measure.map_map (collectNoise_meas ht) hb.paths_meas,
    ← Measure.map_map (collectNoise_meas ht) he.paths_meas,hb.paths_same he]

structure Evolution (H : Cutoff ρ) (M D ν A χ σ T : ℝ) where
  G : Chart H M D ν A χ T
  N : Net
  Q : Measure (Noise T)
  prob : IsProbabilityMeasure Q
  wiener : Wiener T σ Q
  works : ∀ᵐ w ∂Q, N.Works G w

attribute [instance] Evolution.prob

theorem right_meas {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : Measurable (Function.uncurry f)) (a : α) : Measurable (f a) :=
  hf.comp (measurable_const.prodMk measurable_id)

namespace Evolution
variable (E : Evolution H M D ν A χ σ T)

def run (x : Phase) := E.G.flow E.N x
def finish (x : Phase) := E.G.last E.N x

theorem run_meas (x : Phase) : Measurable (E.run x) :=
  right_meas (E.G.flow_meas E.N) x
theorem finish_meas (x : Phase) : Measurable (E.finish x) :=
  right_meas (E.G.last_meas E.N) x

def transition : Kernel Phase Phase :=
  ⟨fun x => E.Q.map (E.finish x),by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [Measure.map_apply (E.finish_meas _) hS]
    exact measurable_measure_prodMk_left ((E.G.last_meas E.N) hS)⟩

instance markov : IsMarkovKernel E.transition :=
  ⟨fun x => Measure.isProbabilityMeasure_map (E.finish_meas x).aemeasurable⟩

theorem test {f : Phase → ℝ} (hf : Measurable f) (x : Phase) :
    (∫ y, f y ∂E.transition x) = ∫ w, f (E.finish x w) ∂E.Q :=
  integral_map (E.finish_meas x).aemeasurable hf.aestronglyMeasurable

theorem zero (E₀ : Evolution H M D ν A χ σ 0) (x : Phase) :
    E₀.transition x = Measure.dirac x := by
  change E₀.Q.map (E₀.finish x) = _
  have he : E₀.finish x =ᵐ[E₀.Q] fun _ => x :=
    E₀.works.mono fun _ hw => E₀.G.flow_first E₀.N hw x
  rw [Measure.map_congr he,Measure.map_const,measure_univ,one_smul]

end Evolution
end Kawasaki.Energy

