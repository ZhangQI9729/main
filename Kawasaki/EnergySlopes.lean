import Kawasaki.EnergyUnique

/-! Finite-mode slopes and their Gaussian likelihood ratios. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}

abbrev Channels := RealMode → ℝ

def Sparse (p : Phase) := ∃ S : Finset RealMode, ∀ i ∉ S, p i = 0

theorem sparse_zero : Sparse 0 := ⟨∅,fun _ _ => rfl⟩

theorem Sparse.smul (h : Sparse p) (r : ℝ) : Sparse (r • p) := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun i hi => by simp [lp.coeFn_smul,hS i hi]⟩

def push (p : Phase) (t : ℝ) (i : RealMode) := t * √(rate i)*p i

theorem push_zero (p : Phase) : push p 0 = 0 := by funext i; simp [push]

theorem push_add (p : Phase) (s t : ℝ) : push p (s+t) = push p s + push p t := by
  funext i; simp [push,add_mul]

def score (σ : ℝ) (p : Phase) (x : Channels) :=
  ∑' i, -(p i * x i)/(σ * √(rate i))

theorem score_eq {S : Finset RealMode} (hS : ∀ i ∉ S, p i = 0) (σ : ℝ) (x : Channels) :
    score σ p x = ∑ i ∈ S, -(p i * x i)/(σ * √(rate i)) :=
  tsum_eq_sum (fun i hi => by simp [hS i hi])

theorem score_meas (hp : Sparse p) (σ : ℝ) : Measurable (score σ p) := by
  obtain ⟨S,hS⟩ := hp
  unfold Measurable
  simp_rw [show score σ p = _ from funext (score_eq hS σ)]
  intro A hA
  exact (show Measurable (fun x : Channels => ∑ i ∈ S, -(p i * x i)/(σ * √(rate i))) by
    fun_prop) hA

theorem score_add (hp : Sparse p) (σ : ℝ) (x y : Channels) :
    score σ p (x+y) = score σ p x + score σ p y := by
  obtain ⟨S,hS⟩ := hp
  simp only [score_eq hS,Pi.add_apply,mul_add,neg_add,add_div,Finset.sum_add_distrib]

theorem score_smul (hp : Sparse p) (σ r : ℝ) (x : Channels) :
    score σ (r • p) x = r * score σ p x := by
  obtain ⟨S,hS⟩ := hp
  have hh (i) (hi : i ∉ S) : (r • p) i = 0 := by simp [lp.coeFn_smul,hS i hi]
  rw [score_eq hh,score_eq hS,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]; ring

def densityStep (σ : ℝ) (p : Phase) (t : ℝ) (x : Channels) :=
  exp (score σ p x - t*‖p‖^2/(2*σ))
def weightStep (σ : ℝ) (p : Phase) (t : ℝ) (x : Channels) :=
  ENNReal.ofReal (densityStep σ p t x)

theorem weight_meas (hp : Sparse p) (σ t : ℝ) : Measurable (weightStep σ p t) :=
  ((score_meas hp σ).sub measurable_const).exp.ennreal_ofReal

theorem weight_none (σ : ℝ) (p : Phase) : weightStep σ p 0 0 = 1 := by
  simp [weightStep,densityStep,score]

theorem weight_add (hp : Sparse p) (σ s t : ℝ) (x y : Channels) :
    weightStep σ p (s+t) (x+y) = weightStep σ p s x * weightStep σ p t y := by
  unfold weightStep densityStep
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,score_add hp]
  congr 2; ring

end Kawasaki.Energy

