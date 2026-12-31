import Kawasaki.Steady
import Kawasaki.PairedEstimate
import Kawasaki.RefreshMGF

/-! Compact support on a fixed grid permits polynomial and
exponential tests before any uniform moment bound is used. -/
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

namespace Steady
variable (h : Steady K β θ Q δ m P)
include h

omit [IsProbabilityMeasure P] in
theorem compact : ∃ S : Set (State N), IsCompact S ∧ ∀ᵐ w ∂P, w ∈ S := by
  obtain ⟨A,ha⟩ := h.bound
  exact ⟨Set.univ ×ˢ Metric.closedBall 0 A,
    (Set.finite_univ (α := Config (Grid N))).isCompact.prod (isCompact_closedBall _ _),
    ha.mono fun w hw => ⟨Set.mem_univ _,by rw [Metric.mem_closedBall,dist_zero_right]; exact hw⟩⟩

theorem allLp {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {F : State N → E} (hf : Continuous F) : AllLp P F := by
  obtain ⟨S,hS,hp⟩ := h.compact
  obtain ⟨A,ha⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  exact fun _ _ => MemLp.of_bound hf.aestronglyMeasurable A (hp.mono ha)

theorem int {F : State N → ℝ} (hf : Continuous F) : Integrable F P := (h.allLp hf).integrable

omit [IsProbabilityMeasure P] in
theorem small (hm : |(m:ℝ)/Fintype.card (Grid N)| ≤ 1/2) :
    ∀ᵐ w ∂P, |spinMean w.1| ≤ 1/2 :=
  h.sector.mono fun _ hw => by rw [spinMean,hw]; exact hm

end Steady

def noise (K : Kac (Grid N)) (δ : ℝ) (w : State N) := fluct K δ w.1 w.2

def project (K : Kac (Grid N)) (δ : ℝ) (u : Grid N → ℝ) (w : State N) :=
  evaluate u (noise K δ w)

def loading (K : Kac (Grid N)) (δ : ℝ) (u : Grid N → ℝ) (x : Grid N) :=
  K.apply u x / δ

theorem noise_cont (K : Kac (Grid N)) (δ : ℝ) : Continuous (noise K δ) := by
  apply continuous_pi
  intro x
  exact ((continuous_of_discreteTopology (f := fun σ => field K σ x/δ)).comp
    continuous_fst).sub ((continuous_apply x).comp continuous_snd)

theorem project_cont (K : Kac (Grid N)) (δ : ℝ) (u : Grid N → ℝ) : Continuous (project K δ u) := by
  unfold project evaluate
  have := noise_cont K δ
  fun_prop

theorem project_eq (K : Kac (Grid N)) (δ : ℝ) (hu : ∑ x, u x = 0)
    (σ : Config (Grid N)) (y : Grid N → ℝ) :
    project K δ u (σ,y) = spinLinear (loading K δ u) σ - evaluate u y := by
  simp only [project,evaluate,noise,fluct,field,mul_sub,sum_sub_distrib,← mul_div_assoc,
    ← sum_div,← sum_mul,hu,zero_mul,sub_zero,loading,spinLinear,Kac.field,K.apply_symm u]

theorem project_deriv (K : Kac (Grid N)) (δ : ℝ) (u : Grid N → ℝ)
    (σ : Config (Grid N)) (y v : Grid N → ℝ) :
    HasDerivAt (fun t => project K δ u (σ,direction y v t)) (-evaluate u v) 0 := by
  have he (t : ℝ) : project K δ u (σ,direction y v t) =
      project K δ u (σ,y) + t*(-evaluate u v) := by
    simp only [project,evaluate,noise,fluct,direction,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      sub_add_eq_sub_sub,mul_sub,sum_sub_distrib,mul_neg,mul_sum,mul_left_comm t]
    ring
  simp_rw [he]
  simpa only [_root_.one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (-evaluate u v)).const_add
    (project K δ u (σ,y))

end Kawasaki.Auxiliary
