import Kawasaki.EnergyBalance

/-! The time integral in the exponential factor is uniformly bounded
on the common subsequence. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
  {b c e : ℝ → Phase} {k j r : ℝ → ℝ}

theorem project_cont (H : Cutoff ρ) (J : ℕ) (i : RealMode) :
    Continuous (fun x : Rough H => project J x i) :=
  continuous_const.mul (Comparison.mode_cont H i)

theorem gradient_cont (H : Cutoff ρ) (J : ℕ) :
    Continuous (gradient (H := H) J) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul ((project_cont H J i).pow 2)

theorem quartic_cont (H : Cutoff ρ) (J : ℕ) :
    Continuous (quartic (H := H) J) := by
  have he (s : Grid (quadN J)) : Continuous (fun x : Rough H => waves (2*J) (quadN J)
      (project J x) s) :=
    continuous_finset_sum _ fun i _ => (project_cont H J i).mul continuous_const
  unfold quartic
  simp only [two_sq,dot,gridPair,Pi.mul_apply]
  exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
    ((he i).mul (he i)).mul ((he i).mul (he i)))

theorem payment_cont (H : Cutoff ρ) (J : ℕ) (ν χ : ℝ) :
    Continuous (payment (H := H) ν χ J) :=
  (continuous_const.mul (gradient_cont H J)).add (continuous_const.mul (quartic_cont H J))

theorem power_cont (H : Cutoff ρ) (J : ℕ) (χ D : ℝ) :
    Continuous (powerSize (H := H) χ D J) := by
  unfold powerSize
  by_cases hc : χ = 0
  · simp only [hc,if_true]; exact continuous_const
  simp only [if_neg hc]
  exact continuous_const.mul (wickAt_cont H D 2 J).norm

def multCost (C ν χ : ℝ) := ν/8 * (threshold C ν χ)^16

def baseRate (C ν A χ D : ℝ) (J : ℕ) (z : Rough H) :=
  1 + 2*growth C ν A χ D J z 0

theorem multCost_nn (C χ : ℝ) (hn : 0 < ν) : 0 ≤ multCost C ν χ := by
  unfold multCost; positivity

theorem baseRate_eq (C ν A χ D : ℝ) (J : ℕ) (z : Rough H) :
    baseRate C ν A χ D J z =
      (1+8/ν*A^2+multCost C ν χ*(1+fieldSize z^16)) +
        multCost C ν χ * powerSize χ D J z^8 := by
  unfold baseRate growth Energy.factor penalty multCost; ring

theorem rate_eq (C ν A χ D : ℝ) (J : ℕ) (z : Rough H) (G : ℝ) :
    1+2*growth C ν A χ D J z G = baseRate C ν A χ D J z + multCost C ν χ*G := by
  unfold baseRate growth Energy.factor penalty multCost; ring

theorem baseRate_cont (H : Cutoff ρ) (C ν A χ D : ℝ) (J : ℕ) :
    Continuous (baseRate (H := H) C ν A χ D J) := by
  have he := power_cont H J χ D
  simp_rw [show baseRate (H := H) C ν A χ D J =
    fun z => (1+8/ν*A^2+multCost C ν χ*(1+fieldSize z^16)) +
        multCost C ν χ*powerSize χ D J z^8 from funext (baseRate_eq _ _ _ _ _ _)]
  unfold fieldSize; fun_prop

def BaseCap (C ν A χ D T : ℝ) (φ : ℕ → ℕ) (z : ℝ → Rough H) (K : ℝ) :=
  ∀ᶠ n in atTop, accum (fun t => baseRate C ν A χ D (φ n) (z t)) T ≤ K

theorem time_int (h : Continuous r) (T : ℝ) : Integrable r (timeLaw T) :=
  h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem Ready.cap (hz : Ready M D χ T φ z v) (C A : ℝ) (hn : 0 < ν) :
    ∃ K : ℝ, BaseCap C ν A χ D T φ z K := by
  obtain ⟨B,hB⟩ := hz.sq
  let F (t : ℝ) := 1 + 8/ν*A^2 + multCost C ν χ*(1+fieldSize (z t)^16)
  have hz' := hz.cont
  have hm : Continuous F := by unfold F fieldSize; fun_prop
  refine ⟨accum F T + multCost C ν χ*B,?_⟩
  filter_upwards [hB] with n hh
  simp_rw [accum,baseRate_eq]
  have hi := time_int (((power_cont H (φ n) χ D).comp hz').pow 8) T
  erw [integral_add (time_int hm T) (hi.const_mul _),integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (multCost_nn _ _ hn))

end Kawasaki.Energy

