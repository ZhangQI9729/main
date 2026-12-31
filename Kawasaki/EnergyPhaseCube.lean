import Kawasaki.EnergyCubicTest

/-! Tests of the actual phase space Wick cutoffs. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

def cubicAt (ρ : Plane → ℝ) (D M : ℝ) (J : ℕ) (i : RealMode) (p : Phase) :=
  read (wickApprox ρ D 3 J (spectrum M p)) i

theorem cubicAt_cont (ρ : Plane → ℝ) (D M : ℝ) (J : ℕ) (i : RealMode) :
    Continuous (cubicAt ρ D M J i) :=
  (RealMode.read_cont i).comp ((wickApprox_cont ρ D 3 J).comp (spectrum_cont M))

theorem loc_spec (hx : RealAt M x) : spectrum M (loc x) = data x :=
  spectrum_state ((little_bound _ _ _).sobolev H (by norm_num [roughOrder] :
    -1 < roughOrder)).1 hx.2 hx.1

theorem cubicAt_loc (hx : RealAt M x) (D : ℝ) (J : ℕ) (i : RealMode) :
    cubicAt ρ D M J i (loc x) = Comparison.mode i (wickAt D 3 J x) := by
  rw [cubicAt,loc_spec hx,Comparison.mode,wickAt,wickField_coeff,lower_coeff]; rfl

def gridAt (ρ : Plane → ℝ) (M : ℝ) (J : ℕ) (p : Phase) :=
  nodes ρ J (quadN J) (spectrum M p)

theorem gridAt_diff (H : Cutoff ρ) (hJ : 0 < J) (M : ℝ) (p q : Phase) :
    gridAt ρ M J p - gridAt ρ M J q = slice ρ J (p-q) := by
  rw [gridAt,gridAt,nodes_diff H hJ (spectrum_real M p) (spectrum_mean M p)
    (spectrum_real M q) (spectrum_mean M q),slice]
  congr 1
  funext i
  simp only [row,read_sub,spectrum_read,amplitudes,Pi.sub_apply,lp.coeFn_sub,mul_sub]

def testWave (J : ℕ) (i : RealMode) :=
  waves (2*J) (quadN J) (axis i 1)

theorem testWave_one (hi : i ∈ cut (2*J)) : one (testWave J i) = √(1+rate i) := by
  rw [testWave,← sqrt_sq (one_nonneg _),waves_one (by unfold quadN; omega),
    Finset.sum_eq_single_of_mem i hi,axis_same,one_pow,mul_one]
  intro j _ hj
  simp [axis_other hj]

theorem testWave_dot (hi : i ∈ cut (2*J)) (y : Grid (quadN J) → ℝ) :
    dot (testWave J i) y = read (spec y) i := by
  rw [testWave,dot_waves (by unfold quadN; omega),Finset.sum_eq_single_of_mem i hi,axis_same,one_mul]
  intro j _ hj
  simp [axis_other hj]

theorem cubicAt_diff (H : Cutoff ρ) (hi : i ∈ cut (2*J)) (D M : ℝ) (p q : Phase) :
    let V := smoothVariance ρ D J
    cubicAt ρ D M J i p - cubicAt ρ D M J i q =
      dot (testWave J i) (poly 3 V (gridAt ρ M J p) - poly 3 V (gridAt ρ M J q)) := by
  intro V
  rw [testWave_dot hi,spec_sub,gridAt,gridAt,show V = _ from rfl,
    nodes_wick H (spectrum_real _ _) (by unfold quadN; omega),
    nodes_wick H (spectrum_real _ _) (by unfold quadN; omega),read_sub]
  rfl

end Kawasaki.Energy

