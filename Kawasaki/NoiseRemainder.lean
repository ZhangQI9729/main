import Kawasaki.LinearNoise

/-! The scalar stationary identity keeps the whole compensated
jump difference. The leading second-order term is identified later. -/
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

def correction (K : Kac (Grid N)) (β Q : ℝ) (v : Grid N → ℝ) (σ : Config (Grid N))
    (x : ℝ) (φ : ℝ → ℝ) (d : ℝ) :=
  Q * ∑ i, ∑ j, K.auxRate β σ i j *
    (φ (x+(spinLinear v (exch i j σ)-spinLinear v σ)) - φ x -
      d*(spinLinear v (exch i j σ)-spinLinear v σ))

theorem correction_eq (K : Kac (Grid N)) (β Q δ d : ℝ) (hu : ∑ x, u x = 0)
    (σ : Config (Grid N)) (y : Grid N → ℝ) (φ : ℝ → ℝ) :
    K.auxGenerator β Q (fun τ => φ (project K δ u (τ,y))) σ =
      d*K.auxGenerator β Q (spinLinear (loading K δ u)) σ +
      correction K β Q (loading K δ u) σ (project K δ u (σ,y)) φ d := by
  simp only [correction,Kac.auxGenerator,project_eq K δ hu,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show spinLinear (loading K δ u) σ - evaluate u y +
    (spinLinear (loading K δ u) (exch i j σ)-spinLinear (loading K δ u) σ) =
      spinLinear (loading K δ u) (exch i j σ) - evaluate u y by ring]
  ring

@[fun_prop] theorem velocity_cont (K : Kac (Grid N)) (β θ Q δ : ℝ) :
    Continuous (fun w : State N => velocity K β θ Q δ w.1 w.2) := by
  have hu : Continuous (fun w : State N => K.apply (force K β θ Q δ w.1)) :=
    (continuous_of_discreteTopology (f := fun σ => K.apply (force K β θ Q δ σ))).comp
      continuous_fst
  apply Continuous.add _ hu
  unfold relax Kac.apply
  fun_prop

omit [IsProbabilityMeasure P] in
theorem Steady.scalar (h : Steady K β θ Q δ m P) (hm : |(m:ℝ)/Fintype.card (Grid N)| < 1)
    (hu : ∑ x, u x = 0) {φ d : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : Continuous d) (he : ∀ x, HasDerivAt φ (d x) x) :
    (∫ w, d (project K δ u w) * project K δ (relax K Q θ u) w +
      correction K β Q (loading K δ u) w.1 (project K δ u w) φ (d (project K δ u w)) ∂P) = 0 := by
  let F (y : Grid N → ℝ) (σ : Config (Grid N)) := φ (project K δ u (σ,y))
  let G (w : State N) := d (project K δ u w)*(-evaluate u (velocity K β θ Q δ w.1 w.2))
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_pi.mpr
    intro σ
    apply hφ.comp
    dsimp only [project,evaluate,noise,fluct]
    fun_prop
  have hG : Continuous G := by
    apply (hd.comp (project_cont K δ u)).mul
    unfold evaluate
    have hh := velocity_cont K β θ Q δ
    exact (continuous_finset_sum _ fun i _ => continuous_const.mul
      ((continuous_apply i).comp hh)).neg
  have hD (σ : Config (Grid N)) (y : Grid N → ℝ) :
      HasDerivAt (fun r => F (direction y (velocity K β θ Q δ σ y) r) σ) (G (σ,y)) 0 := by
    have ha := (he _).comp (0:ℝ) (project_deriv K δ u σ y (velocity K β θ Q δ σ y))
    rw [direction_zero] at ha
    exact ha
  apply Eq.trans _ (h.generator F G hF hG.measurable hD)
  apply integral_congr_ae
  filter_upwards [h.sector] with w hw
  have hs : |spinMean w.1| < 1 := by rw [spinMean,hw]; exact hm
  rcases w with ⟨σ,y⟩
  dsimp only [G,F]
  rw [correction_eq K β Q δ (d (project K δ u (σ,y))) hu,
    ← drift_cancellation K β θ Q δ hs u y]
  ring

end Kawasaki.Auxiliary
