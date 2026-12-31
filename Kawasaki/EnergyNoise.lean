import Kawasaki.EnergyPrefix

/-! Continuous coordinate noise paths and a countable Borel encoding. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}

scoped instance winMeas {E : Type} [TopologicalSpace E] : MeasurableSpace C(Window T,E) := borel _
scoped instance winBorel {E : Type} [TopologicalSpace E] : BorelSpace C(Window T,E) := ⟨rfl⟩

abbrev Noise (T : ℝ) := RealMode → C(Window T,ℝ)
abbrev Trajectory (T : ℝ) := C(Window T,Phase)

def clock (ht : 0 ≤ T) : ℕ → Window T :=
  letI : Nonempty (Window T) := ⟨⟨0,le_rfl,ht⟩⟩
  TopologicalSpace.denseSeq _

theorem clock_dense (ht : 0 ≤ T) : DenseRange (clock ht) := by
  letI : Nonempty (Window T) := ⟨⟨0,le_rfl,ht⟩⟩
  exact TopologicalSpace.denseRange_denseSeq _

def sampleNoise (ht : 0 ≤ T) (w : Noise T) (i : RealMode) (j : ℕ) := w i (clock ht j)

theorem noise_embed (ht : 0 ≤ T) : MeasurableEmbedding (sampleNoise ht) := by
  have hm : Measurable (sampleNoise ht) := measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun n => (continuous_eval_const (clock ht n)).measurable.comp
      (measurable_pi_apply i)
  apply hm.measurableEmbedding
  intro w w' he
  funext i
  exact DFunLike.coe_injective ((clock_dense ht).equalizer (w i).continuous (w' i).continuous
    (congrFun he i))

def collectNoise (ht : 0 ≤ T) (F : RealMode → Window T → ℝ) : Noise T :=
  (noise_embed ht).invFun (fun i j => F i (clock ht j))

theorem collectNoise_meas (ht : 0 ≤ T) : Measurable (collectNoise ht) :=
  (noise_embed ht).measurable_invFun.comp (measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun j => (measurable_pi_apply (clock ht j)).comp (measurable_pi_apply i))

theorem collectNoise_eval (ht : 0 ≤ T) {F : RealMode → Window T → ℝ}
    (hc : ∀ i, Continuous (F i)) (i : RealMode) (r : Window T) :
    collectNoise ht F i r = F i r := by
  let w : Noise T := fun i => ⟨F i,hc i⟩
  change (noise_embed ht).invFun (sampleNoise ht w) i r = w i r
  rw [(noise_embed ht).leftInverse_invFun w]

def noisePath (ht : 0 ≤ T) (B : RealMode → ℝ → W → ℝ) (w : W) :=
  collectNoise ht (DiagonalBracket.paths T B w)

theorem noisePath_meas (ht : 0 ≤ T) {B : RealMode → ℝ → W → ℝ} {q : RealMode → ℝ}
    (h : DiagonalBracket P 𝓕 T B q) :
    Measurable (noisePath ht B) := (collectNoise_meas ht).comp h.paths_meas

theorem noisePath_eval (ht : 0 ≤ T) {B : RealMode → ℝ → W → ℝ} {q : RealMode → ℝ}
    (h : DiagonalBracket P 𝓕 T B q) :
    ∀ᵐ w ∂P, ∀ i (r : Window T), noisePath ht B w i r = B i r w := by
  filter_upwards [ae_all_iff.mpr fun i => (h.diag i).left.cont] with w hw
  exact collectNoise_eval ht (F := DiagonalBracket.paths T B w)
    (fun i => continuousOn_iff_continuous_restrict.mp (hw i))

end Kawasaki.Energy

