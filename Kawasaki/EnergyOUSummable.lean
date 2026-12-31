import Kawasaki.EnergyOUTransition

/-! Strict decay and the finite stationary H⁻¹ trace under exactly the stable spectral threshold. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A M T D C K L t : ℝ}
  {ht : 0 ≤ T} {X Y : Trajectory T} {p q : Phase} {i : RealMode} {n : ℕ}
  {w v : Noise T} {φ : ℕ → ℕ}
  {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m} {B : RealMode → ℝ → W → ℝ} {σ : ℝ} {G : ℝ → ℝ}

def stableConstant (ν A : ℝ) := ν - max A 0 / (4*π^2)

theorem stableConstant_pos (hn : 0 < ν) (ha : A < 4*π^2*ν) : 0 < stableConstant ν A := by
  rw [stableConstant,sub_pos,div_lt_iff₀ (by positivity),mul_comm ν]
  exact max_lt ha (by positivity)

theorem stableConstant_le (ν A : ℝ) (i : RealMode) :
    stableConstant ν A * rate i ≤ ν*rate i - A := by
  rw [stableConstant,sub_mul]
  apply sub_le_sub_left
  have h : 0 ≤ max A 0 / (4*π^2) := by positivity
  have he := mul_le_mul_of_nonneg_left (lowest_omega i.1.nonzero) h
  rw [div_mul_cancel₀ _ (by positivity : 4*π^2 ≠ 0)] at he
  exact (le_max_left _ _).trans he

theorem stable_trace (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν) (hA : A < 4*π^2*ν) :
    Summable (fun i => OU.equilibriumVar a d ν A i / rate i) ∧
    Summable (fun i => OU.equilibriumVar a d ν A i / (1+rate i)) := by
  have hc := stableConstant_pos hn hA
  have hu (i) := (OU.equilibriumVar_pos ha hd hn hA i).le
  have hh : Summable (fun i => OU.equilibriumVar a d ν A i / rate i) := by
    refine ((RealMode.weight_sum zero_lt_one).mul_left ((1/(a*d^2))/(2*stableConstant ν A))).of_nonneg_of_le
      (fun i => div_nonneg (hu i) (rate_pos i).le) (fun i => ?_)
    have hi := rate_pos i
    calc
      _ ≤ ((1/(a*d^2))/(2*(stableConstant ν A * rate i))) / rate i := by
        unfold OU.equilibriumVar
        gcongr
        exact stableConstant_le _ _ _
      _ = _ := by rw [RealMode.weight,one_mul]; field_simp
  refine ⟨hh,hh.of_nonneg_of_le (fun i => div_nonneg (hu i)
    (add_nonneg zero_le_one (rate_pos i).le)) fun i => ?_⟩
  exact div_le_div_of_nonneg_left (hu i) (rate_pos i) (le_add_of_nonneg_left zero_le_one)

end Kawasaki.Energy

