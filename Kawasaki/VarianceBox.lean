import Kawasaki.RowCenter
import Kawasaki.ComparableSymbols

/-! The comparison field uses the exact auxiliary variances on the
same real Fourier box, with the zero mode removed. -/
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
variable {B D r : ℝ}

def gaussianGrid (N : ℕ) (ψ : Frequency → ℝ) (z : box N → ℝ) (x : Grid N) :=
  Chaos.lin (Chaos.basis N ψ x) z

def gaussianMeasure (K : Kac (Grid N)) (Q : ℝ) :=
  normalProduct (weights N (K.auxVariance Q 1))

instance gaussianProb (K : Kac (Grid N)) (Q : ℝ) :
    IsProbabilityMeasure (gaussianMeasure K Q) := by unfold gaussianMeasure; infer_instance

theorem variance_even (K : Kac (Grid N)) (Q θ : ℝ) : EvenSymbol (K.auxVariance Q θ) := by
  have he (i : Grid N) : K.symbol (-i) = K.symbol i := by
    simp [Kac.symbol]
  intro i
  simp [Kac.auxVariance,Kac.auxDecay,he]

theorem Scale.cov (a : Scale K β θ Q δ m c B) : Covariance (K.auxVariance Q θ) N B := by
  refine ⟨a.hB,variance_even _ _ _,by simp [Kac.auxVariance],fun i hi =>
    (a.point i (mem_freqBox.mp hi)).1,?_⟩
  intro i hi
  by_cases hi' : i = 0
  · simp [hi',Kac.auxVariance]
  have hl := freqLen_pos hi'
  rw [← div_eq_mul_inv]
  exact (a.point i (mem_freqBox.mp hi)).2.trans
    (div_le_div_of_nonneg_left a.hB.le (by positivity) (by nlinarith))

theorem cov_eval {ι : Type} [Fintype ι] (a : ι → ℝ) (A : Grid N → ι → ℝ) (u : Grid N → ℝ) :
    cov a (fun i => ∑ x, u x*A x i) (fun i => ∑ x, u x*A x i) =
      ∑ x, ∑ y, u x*u y*cov a (A x) (A y) := by
  simp only [cov,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gridCov (K : Kac (Grid N)) (Q : ℝ) (u : Grid N → ℝ) :
    let l i := ∑ x, u x*Chaos.basis N 1 x i
    cov (weights N (K.auxVariance Q 1)) l l = covariance K Q 1 u := by
  have h1 : EvenSymbol 1 := fun _ => rfl
  have he := basis_link h1 h1 (variance_even K Q 1) (by simp [Kac.auxVariance]) N
  have hh := tested_eq u 1 he
  simp only [pow_one,walk,zero_add,Chaos.spectrum,Pi.one_apply,mul_one,_root_.one_mul] at hh
  dsimp only
  rw [cov_eval,hh,sum_index]
  exact sum_congr rfl fun i hi => by rw [centered_index (mem_freqBox.mp hi),mul_comm]

theorem evaluate_grid (u : Grid N → ℝ) (ψ : Frequency → ℝ) :
    (fun z => evaluate u (gaussianGrid N ψ z)) =
      Chaos.lin (fun i => ∑ x, u x*Chaos.basis N ψ x i) := by
  funext z
  simp only [evaluate,gaussianGrid,Chaos.lin,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem Scale.gaussian_moment (a : Scale K β 1 Q δ m c B) (u : Grid N → ℝ) (p : ℕ) :
    (∫ z, evaluate u (gaussianGrid N 1 z)^p ∂gaussianMeasure K Q) =
      normalPower p (covariance K Q 1 u) := by
  apply normalPower_moment _ (a.stable.covariance_nonneg _)
  rw [evaluate_grid,← gridCov]
  exact lin_law a.cov.nonnegative _

end Kawasaki.Auxiliary
