import Kawasaki.BandDomain
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation with respect to a row is justified on the
fixed-grid compact support, independent of its size. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}

def moment (P : Measure (State N)) (K : Kac (Grid N)) (δ : ℝ) (φ : ℝ → ℝ)
    (u : Grid N → ℝ) := ∫ w, φ (project K δ u w) ∂P

def derivative (P : Measure (State N)) (K : Kac (Grid N)) (δ : ℝ) (d : ℝ → ℝ)
    (u v : Grid N → ℝ) := ∫ w, d (project K δ u w)*project K δ v w ∂P

theorem project_add (K : Kac (Grid N)) (δ : ℝ) (u v : Grid N → ℝ) (w : State N) (t : ℝ) :
    project K δ (direction u v t) w = project K δ u w + t*project K δ v w := by
  simp only [project,evaluate,direction,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    sum_add_distrib,mul_assoc,← mul_sum]

namespace Steady
variable (h : Steady K β θ Q δ m P) {φ d : ℝ → ℝ}
include h

theorem moment_cont (hφ : Continuous φ) : Continuous (moment P K δ φ) := by
  obtain ⟨S,hS,hs⟩ := h.compact
  have hc : Continuous (fun z : (Grid N → ℝ) × State N => φ (project K δ z.1 z.2)) := by
    have hn := noise_cont K δ
    unfold project evaluate
    fun_prop
  have hm : P.restrict S = P := Measure.restrict_eq_self_of_ae_mem hs
  have hj := continuous_parametric_integral_of_continuous (μ := P)
    (f := fun u w => φ (project K δ u w)) hc hS
  simp only [hm] at hj
  exact hj

theorem moment_deriv (hφ : Continuous φ) (hd : Continuous d) (he : ∀ x, HasDerivAt φ (d x) x)
    (u v : Grid N → ℝ) :
    HasDerivAt (fun t => moment P K δ φ (direction u v t)) (derivative P K δ d u v) 0 := by
  obtain ⟨S,hS,hs⟩ := h.compact
  let F (t : ℝ) (w : State N) := φ (project K δ (direction u v t) w)
  let G (t : ℝ) (w : State N) := d (project K δ (direction u v t) w)*project K δ v w
  have hc : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G
    simp_rw [project_add]
    have := project_cont K δ u
    have := project_cont K δ v
    exact (hd.comp (((project_cont K δ u).comp continuous_snd).add
      (continuous_fst.mul ((project_cont K δ v).comp continuous_snd)))).mul
      ((project_cont K δ v).comp continuous_snd)
  obtain ⟨A,ha⟩ := ((isCompact_closedBall (0:ℝ) 1).prod hS).exists_bound_of_continuousOn
    hc.continuousOn
  have hm (t : ℝ) : Continuous (F t) := hφ.comp (project_cont K δ _)
  have hg : Continuous (G 0) := (hd.comp (project_cont K δ _)).mul (project_cont K δ v)
  have ht (w : State N) (t : ℝ) : HasDerivAt (fun r => F r w) (G t w) t := by
    simp only [G,F,project_add]
    simpa only [_root_.one_mul] using (he _).comp t
      (((hasDerivAt_id' t).mul_const (project K δ v w)).const_add (project K δ u w))
  have hx := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => A) (Metric.closedBall_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) (h.int (hm 0))
    hg.aestronglyMeasurable (hs.mono fun w hw t ht => ha (t,w) ⟨ht,hw⟩) (integrable_const _)
    (ae_of_all _ fun w t _ => ht w t)).2
  simpa only [G,direction_zero] using hx

end Steady
end Kawasaki.Auxiliary
