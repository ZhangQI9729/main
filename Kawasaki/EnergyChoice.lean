import Kawasaki.EnergyClip

/-! Quantized bounded feedback from two observations. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {l h u : Window T} {Q : Measure (Noise T)} {w v : Noise T}
    {D E : Type} {F : Noise T → D} {G : Noise T → E} {R K : ℝ}
open Comparison
variable {b₁ b₂ : ℝ → Phase} {v₁ v₂ : Noise T}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {M D₀ ν A χ : ℝ} {x y z : Phase}
  {G₀ : Chart H M D₀ ν A χ T} {N : Net} {S : Schedule Q σ R l}
variable {k : ℝ → ℝ} {ε : ℝ} {n m j : ℕ}

def sparseNet := Classical.choose (net_in sparse_dense)
theorem sparsePt (i : ℕ) : Sparse (sparseNet.pt i) := Classical.choose_spec (net_in sparse_dense) i

def choosePulse (hR : 0 < R) (n : ℕ) (f : Noise T → Phase) (hm : Measurable f)
    (hp : Past Q l f) : Decision Q l R where
  idx := sparseNet.idx n ∘ f
  coeff i := clip R (sparseNet.pt i)
  meas := (sparseNet.idx_meas n).comp hm
  past := hp.comp _
  sparse i := (sparsePt i).smul _
  bound _ := clip_bound hR _

theorem chosen_error (hR : 0 < R) (n : ℕ) (f : Noise T → Phase) (hm : Measurable f)
    (hp : Past Q l f) (w : Noise T) :
    ‖(choosePulse hR n f hm hp).value w - clip R (f w)‖ ≤ 2 * mesh n := by
  refine (clip_lip hR (sparseNet.approx n (f w)) (f w)).trans ?_
  rw [← dist_eq_norm,dist_comm]
  exact mul_le_mul_of_nonneg_left (sparseNet.dist_lt n (f w)).le (by norm_num)

namespace Chart
variable (G : Chart H M D₀ ν A χ T)

theorem initial_past (hQ : Wiener T σ Q) (hσ : 0 < σ)
    (hx : ∀ᵐ w ∂Q, G.validKey x w) (l : Window T) :
    Past Q l (fun w => G.traceAt x w l) := by
  have hu := G.past_trace hQ hσ (Past.const Q l (0 : Noise T))
    (x := x) (by simpa using hx)
  simpa using hu

theorem eval_meas (x : Phase) (l : Window T) : Measurable (fun w => G.traceAt x w l) :=
  (continuous_eval_const l).measurable.comp (right_meas G.trace_meas x)

def target (S : Schedule Q σ R l) (x y : Phase) (k : ℝ → ℝ) (w : Noise T) :=
  k l • (G.traceAt x w l - G.traceAt y (S.apply w) l)

theorem target_meas (S : Schedule Q σ R l) (x y : Phase) (k : ℝ → ℝ) :
    Measurable (G.target S x y k) :=
  measurable_const.smul ((G.eval_meas x l).sub ((G.eval_meas y l).comp S.meas))

theorem target_past (S : Schedule Q σ R l) (hQ : Wiener T σ Q) (hσ : 0 < σ)
    (hx : ∀ᵐ w ∂Q, G.validKey x w) (hy : ∀ᵐ w ∂Q, G.validKey y w) (k : ℝ → ℝ) :
    Past Q l (G.target S x y k) :=
  ((G.initial_past hQ hσ hx l).pair (S.past_trace hQ hσ hy)).comp (fun z => k l • (z.1 - z.2))

end Chart

end Kawasaki.Energy

