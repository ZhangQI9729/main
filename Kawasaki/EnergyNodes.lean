import Kawasaki.EnergyCutoff
import Kawasaki.MatchingPaths

/-! Discrete evaluation of a field and of the defect in its smooth cubic. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}

def data (x : Rough H) := coeff H roughOrder x
def project (J : ℕ) (x : Rough H) := row ρ J (data x)
def valGrid (J N : ℕ) (x : Rough H) := nodes ρ J N (data x)
def wickAt (D : ℝ) (m J : ℕ) (x : Rough H) := wickField H (-1) roughOrder D m J (lower H x)
def approx (J : ℕ) (x : Rough H) := smoothApprox H roughOrder J (data x)
def remainder (D : ℝ) (J : ℕ) (x v : Rough H) := approx J v - wickAt D 3 J x
def defect (D : ℝ) (J N : ℕ) (x v : Rough H) :=
  valGrid J N v - poly 3 (smoothVariance ρ D J) (valGrid J N x)

def quadCost : ℝ := 6 * 64^|roughOrder|
def gridSize (J : ℕ) (x : Rough H) := quadCost * ‖approx J x‖
def fieldSize (x : Rough H) := quadCost * (H.smoothC * ‖x‖)

theorem quad_pos : 0 < quadCost := by unfold quadCost; positivity

theorem data_sub (x y : Rough H) : data (x-y) = data x - data y := coeff_sub _ _ _ _

theorem project_sub (J : ℕ) (x y : Rough H) :
    project J (x-y) = project J x - project J y := by
  funext i
  simp only [project,data_sub,row,read_sub,mul_sub,Pi.sub_apply]

theorem project_eq (J : ℕ) (x : Rough H) (i : RealMode) :
    project J x i = filterMode ρ J i * Comparison.mode i x := rfl

theorem spec_val (hJ : 0 < J) (hN : 2*J ≤ N) (hv : RealSpectrum (data v)) :
    spec (valGrid J N v) = data (approx J v) := by
  rw [valGrid,spec_nodes H hJ hv hN,approx]
  unfold data
  rw [smooth_coeff H _ (by positivity : (0:ℝ) < J)]

theorem spec_poly (hN : 2*m*J ≤ N) (hx : RealSpectrum (data x)) (D : ℝ) :
    spec (poly m (smoothVariance ρ D J) (valGrid J N x)) = data (wickAt D m J x) := by
  rw [valGrid,nodes_wick H hx hN,wickAt]
  unfold data
  rw [wickField_coeff,lower_coeff]

theorem spec_defect (hJ : 0 < J) (hN : 6*J ≤ N) (hx : RealSpectrum (data x))
    (hv : RealSpectrum (data v)) (D : ℝ) :
    spec (defect D J N x v) = data (remainder D J x v) := by
  rw [defect,spec_sub,spec_val hJ (by omega) hv,spec_poly (by omega) hx,remainder,data_sub]

theorem size_val (hJ : 0 < J) (hN : 2*J ≤ N) (hz : RealSpectrum (data z)) :
    size ρ (valGrid J N z) ≤ fieldSize z := by
  have hh : size ρ (valGrid J N z) ≤ gridSize J z := by
    apply size_spec H
    rw [spec_val hJ hN hz]
    exact little_bound _ _ _
  exact hh.trans (mul_le_mul_of_nonneg_left
    (H.smooth_bound (by exact_mod_cast hJ : (1:ℝ) ≤ J) (little_bound _ _ _)) quad_pos.le)

theorem size_poly (hN : 2*m*J ≤ N) (hx : RealSpectrum (data x)) (D : ℝ) :
    size ρ (poly m (smoothVariance ρ D J) (valGrid J N x)) ≤ quadCost*‖wickAt D m J x‖ := by
  apply size_spec H
  rw [spec_poly hN hx]
  exact little_bound _ _ _

theorem size_residue (hJ : 0 < J) (hN : 6*J ≤ N) (hx : RealSpectrum (data x))
    (hy : RealSpectrum (data y)) (hf : RealSpectrum (data f)) (hg : RealSpectrum (data g)) (D : ℝ) :
    size ρ (defect D J N x f - defect D J N y g) ≤
      quadCost * ‖remainder D J x f - remainder D J y g‖ := by
  apply size_spec H
  rw [spec_sub,spec_defect hJ hN hx hf,spec_defect hJ hN hy hg,← data_sub]
  exact little_bound _ _ _

end Kawasaki.Energy

