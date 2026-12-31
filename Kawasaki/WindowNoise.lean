import Kawasaki.NoiseLaw
import Kawasaki.FourierBrownian

/-! The joint input law on a finite interval is fixed by its initial
marginal. We do not extend the given martingales beyond that interval. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Kawasaki.DiagonalBracket
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
    {W' : Type} [m' : MeasurableSpace W'] {R : Measure W'} [IsProbabilityMeasure R]
    {𝓖 : Filtration ℝ m'} {C : ι → ℝ → W' → ℝ} {T a d : ℝ}
open BrownianTimes

def paths (T : ℝ) (B : ι → ℝ → W → ℝ) (w : W) (i : ι) (t : Window T) := B i t.val w

variable (h : DiagonalBracket P 𝓕 T B v) (g : DiagonalBracket R 𝓖 T C v)
include h

omit [IsProbabilityMeasure P] in
theorem paths_meas : Measurable (paths T B) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ (h.read_meas i)

theorem input_prod {E : Type} [MeasurableSpace E] {Z : W → E} (hz : Measurable[𝓕 0] Z) :
    P.map (fun w => (Z w,paths T B w)) = (P.map Z).prod (P.map (paths T B)) :=
  (indepFun_iff_map_prod_eq_prod_map_map (hz.mono (𝓕.le _) le_rfl).aemeasurable
    h.paths_meas.aemeasurable).mp (h.independent_initial hz)

include g

theorem scalar_same (i : ι) :
    P.map (fun w (t : Window T) => B i t.val w) =
    R.map (fun w (t : Window T) => C i t.val w) := by
  apply pi_law_ext
  intro S
  rw [Measure.map_map (Finset.measurable_restrict _) (measurable_pi_lambda _ (h.read_meas i)),
    Measure.map_map (Finset.measurable_restrict _) (measurable_pi_lambda _ (g.read_meas i))]
  let f : Unit → ι := fun _ => i
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨μ,_,hμ⟩ := finiteLaw (v ∘ f) S
  exact (((hμ (h.reindex hf)).map (measurable_pi_apply ())).law).trans
    ((hμ (g.reindex hf)).map (measurable_pi_apply ())).law.symm

theorem paths_same : P.map (paths T B) = R.map (paths T C) := by
  have h₁ := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun i w (t : Window T) => B i t.val w) fun i =>
      measurable_pi_lambda _ (h.read_meas i)).mp h.independent
  have h₂ := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun i w (t : Window T) => C i t.val w) fun i =>
      measurable_pi_lambda _ (g.read_meas i)).mp g.independent
  unfold paths
  rw [h₁,h₂]
  simp_rw [h.scalar_same g]

theorem inputs_same {E : Type} [MeasurableSpace E] {Z : W → E} {Z' : W' → E}
    (hz : Measurable[𝓕 0] Z) (hz' : Measurable[𝓖 0] Z') (he : P.map Z = R.map Z') :
    P.map (fun w => (Z w,paths T B w)) = R.map (fun w => (Z' w,paths T C w)) := by
  rw [h.input_prod hz,g.input_prod hz',he,h.paths_same g]

omit h g [IsProbabilityMeasure P] in
theorem of_brackets {N : Probe → ℝ → W → ℝ}
    (hn : ∀ p q, LinearBracket P 𝓕 T (N p) (N q) (p.energy q a d)) :
    DiagonalBracket P 𝓕 T (N ∘ RealMode.probe) (fun i => 1/(a*d^2)*RealMode.rate i) := by
  constructor
  · intro i
    simpa only [RealMode.energy,if_pos rfl] using hn (RealMode.probe i) (RealMode.probe i)
  · intro i j hne
    simpa only [RealMode.energy,if_neg hne] using hn (RealMode.probe i) (RealMode.probe j)

end Kawasaki.DiagonalBracket
