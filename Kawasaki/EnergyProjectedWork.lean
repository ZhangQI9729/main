import Kawasaki.EnergyLowFlux
import Kawasaki.EnergyLinearWork

/-! Identification of low-frequency linear and cubic pairings with the finite grid sums. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {U : ℝ}

theorem test_linear (H : Cutoff ρ) (hm : 0 < m) (h : 2*m ≤ n) (M : ℝ) (p q : Phase) :
    (∑ i ∈ cut (2*m), component ρ m p i * amplitudes q i) =
      dot (liftLow ρ m n p) (gridAt ρ M n q) := by
  have hn : 0 < n := by omega
  rw [liftLow,dot_waves (by unfold quadN; omega),gridAt,
    spec_nodes H hn (spectrum_real _ _) (by unfold quadN; omega),row_read H]
  apply Finset.sum_congr rfl
  intro i hi
  rw [row,spectrum_read,filterMode,H.one (by positivity : 0 < (n:ℝ))
    (mem_cut.mp (cut_subset h hi)),one_mul]

theorem test_cubic (H : Cutoff ρ) (h : m ≤ n) (D M : ℝ) (p q : Phase) :
    (∑ i ∈ cut (2*m), component ρ m p i * cubicAt ρ D M n i (p+q)) =
      dot (liftLow ρ m n p) (poly 3 (smoothVariance ρ D n) (gridAt ρ M n (p+q))) := by
  rw [liftLow,dot_waves (by unfold quadN; omega),gridAt,
    nodes_wick H (spectrum_real _ _) (by unfold quadN; omega)]
  rfl

def projectedWork (ρ : Plane → ℝ) (A χ D M : ℝ) (m n : ℕ) (p q : Phase) :=
  2*A*(∑ i ∈ cut (2*m), component ρ m p i * amplitudes q i) -
    2*χ*(∑ i ∈ cut (2*m), component ρ m p i * cubicAt ρ D M n i (p+q))

def NoiseBound (ρ : Plane → ℝ) (D M U : ℝ) (n : ℕ) (q : Phase) :=
  let z := gridAt ρ M n q
  size ρ z ≤ U ∧ size ρ (poly 2 (smoothVariance ρ D n) z) ≤ U ∧
    size ρ (poly 3 (smoothVariance ρ D n) z) ≤ U

end Kawasaki.Energy

