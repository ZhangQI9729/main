import Kawasaki.EnergyWeightedLaw

/-! Exact Cameron–Martin identity for a finite-mode rectangular pulse. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
open BrownianTimes
variable {S : Finset (Window T)} {u : Window T}
variable {l h : Window T} {Q : Measure (Noise T)} {w v : Noise T}

def noiseDelta (l h : Window T) (w : Noise T) (i : RealMode) := w i h - w i l
def bill (σ : ℝ) (p : Phase) (l h : Window T) (w : Noise T) :=
  weightStep σ p (h.val-l.val) (noiseDelta l h w)

theorem delta_meas (l h : Window T) : Measurable (noiseDelta l h) :=
  measurable_pi_lambda _ fun i =>
    (((continuous_eval_const _).measurable.comp (measurable_pi_apply i)).sub
      ((continuous_eval_const _).measurable.comp (measurable_pi_apply i)))

theorem bill_meas (hp : Sparse p) (σ : ℝ) (l h : Window T) : Measurable (bill σ p l h) :=
  (weight_meas hp _ _).comp (delta_meas l h)

theorem bill_pos (σ : ℝ) (p : Phase) (l h : Window T) (w : Noise T) :
    0 < bill σ p l h w := ENNReal.ofReal_pos.mpr (exp_pos _)

def readings (ht : 0 ≤ T) (w : Noise T) (j : ℕ) (i : RealMode) := w i (clock ht j)

theorem readings_embedding (ht : 0 ≤ T) : MeasurableEmbedding (readings ht) := by
  have hm : Measurable (readings ht) := measurable_pi_lambda _ fun j =>
    measurable_pi_lambda _ fun i => (continuous_eval_const (clock ht j)).measurable.comp
      (measurable_pi_apply i)
  exact hm.measurableEmbedding fun _ _ he => (noise_embed ht).injective
    (funext fun i => funext fun j => congrFun (congrFun he j) i)

theorem noise_pulse [IsProbabilityMeasure P] (hb : DiagonalBracket P 𝓕 T B (fun i => σ*rate i))
    (hσ : 0 < σ) (hp : Sparse p) (ht : 0 ≤ T) (hl : l ≤ h) :
    Weighted P (noisePath ht B) (fun w => noisePath ht B w + pulse T l h p)
      (bill σ p l h ∘ noisePath ht B) := by
  have hm := noisePath_meas ht hb
  apply weighted_path (readings_embedding ht) hm (hm.add measurable_const) ((bill_meas hp _ _ _).comp hm)
  intro J
  let S := insert l (insert h (J.image (clock ht)))
  let d (j : J) : S := ⟨clock ht j,Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j.property))⟩
  let F (x : RealMode → S → ℝ) (j : J) (i : RealMode) := x i (d j)
  have hf : Measurable F := measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun i =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  apply ((full_pulse (S := S) hb hσ hp hl (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).map hf).congr
  · filter_upwards [noisePath_eval ht hb] with w hw
    exact funext fun j => funext fun i => (hw i (clock ht j)).symm
  · filter_upwards [noisePath_eval ht hb] with w hw
    exact funext fun j => funext fun i => congrArg (· + pulse T l h p i (clock ht j))
      (hw i (clock ht j)).symm
  filter_upwards [noisePath_eval ht hb] with w hw
  exact congrArg (weightStep σ p (h.val-l.val)) (funext fun i =>
    congrArg₂ (· - ·) (hw i h).symm (hw i l).symm)

end Kawasaki.Energy

