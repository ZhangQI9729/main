import Kawasaki.NoiseLp
import Kawasaki.GaussRem

/-! Fixed-time observables of the actual spin/remainder pair. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c B : ℝ} {m : ℤ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}

def observed (K : Kac (Grid N)) (β θ Q δ : ℝ) (X : ℝ → Ω → Config (Grid N))
    (t : ℝ) (w : Ω) : State N := (X t w,remainder K β θ Q δ X t w)

omit [IsProbabilityMeasure μ] in
theorem lp_map {f : Ω → State N} (hf : Measurable f) {G : State N → ℝ} (hG : Continuous G)
    (p : ℝ≥0∞) : lpNorm (fun w => G (f w)) p μ = lpNorm G p (μ.map f) := by
  change lpNorm (G ∘ f) p μ = _
  rw [lpNorm,lpNorm,if_pos (hG.measurable.comp hf).aestronglyMeasurable,
    if_pos hG.aestronglyMeasurable,eLpNorm_map_measure hG.aestronglyMeasurable hf.aemeasurable]

variable (h : Chain (K.auxStationary β hQ m hm hp) μ X) (k : Scale K β θ Q δ m c B)
include h k

theorem observed_lp {G : State N → ℝ} (hG : Continuous G) (t : ℝ) (p : ℝ≥0∞) :
    lpNorm (fun w => G (observed K β θ Q δ X t w)) p μ =
      lpNorm G p (μ.map (observed K β θ Q δ X 0)) := by
  have hy := driven h k.invariant k.stable (k.sector.trans_lt (by norm_num)) δ
  unfold observed
  rw [lp_map (hy.pair t) hG,hy.stationary]

theorem observed_all {G : State N → ℝ} (hG : Continuous G) :
    AllLp μ (fun w => G (observed K β θ Q δ X 0 w)) := by
  have hy := driven h k.invariant k.stable (k.sector.trans_lt (by norm_num)) δ
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hy.pair 0).aemeasurable
  have hr := steady h hy (fun w => remainder_center _ _ _ _ _ _ _ w)
  exact fun p hp => (hr.allLp hG p hp).comp_of_map (hy.pair 0).aemeasurable

end Kawasaki.Auxiliary
