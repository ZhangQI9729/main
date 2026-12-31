import Kawasaki.EnergySupport
import Kawasaki.EnergyCoercive

/-! Exact quadrature on the real sine and cosine system. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {u v : Spectrum} {x y : Phase} {i : RealMode} {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
open Finset
open Auxiliary (cx)
variable {J N m n : ℕ} {p q : RealMode → ℝ} {f g : Grid N → ℝ}
  {C D F R B L U G Z : ℝ}

def waves (J N : ℕ) (p : RealMode → ℝ) (x : Grid N) := series (cut J) p (gridPoint x)
def spec (f : Grid N → ℝ) := fourierT (extension (cx f))

theorem spec_eval (f : Grid N → ℝ) (hk : k ∈ freqBox N) :
    spec f k = dft (cx f) (index N k) := by rw [spec,extension_coeff,if_pos hk]

theorem spec_sub (f g : Grid N → ℝ) : spec (f - g) = spec f - spec g := by
  funext k
  simp only [spec,extension_coeff,Pi.sub_apply]
  split
  · simp [cx,dft,rawFT,sub_mul,sum_sub_distrib,sub_div]
  · simp

theorem dot_waves (hN : J ≤ N) (p : RealMode → ℝ) (f : Grid N → ℝ) :
    dot (waves J N p) f = ∑ i ∈ cut J, p i * read (spec f) i := by
  have hv (i : RealMode) (x : Grid N) :
      value i (gridPoint x) = Kawasaki.wave (index N i.1.val) (phase i.2) x := by
    rw [value,torusWave,charT_grid]; rfl
  simp only [waves,dot,gridPair,series,hv,sum_mul,mul_assoc]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hk : -i.1.val ∈ freqBox N := freqBox_mono hN
    (mem_filter.mp (mem_disk.mpr (by rw [freqLen_neg]; exact mem_cut.mp hi) :
      -i.1.val ∈ disk J)).1
  rw [RealMode.read,spec_eval _ hk,index_neg]
  unfold cx
  rw [← pair_wave,gridPair,← mul_sum,mul_left_comm]
  simp [mul_comm]

theorem waves_ext (hN : J ≤ N) (p : RealMode → ℝ) :
    extension (cx (waves J N p)) = trigSum (disk J) (assemble 0 p) := by
  have he : cx (waves J N p) =
      fun x : Grid N => trigSum (disk J) (assemble 0 p) (gridPoint x) := by
    funext x
    exact (zero_projection _ _ _).symm
  rw [he]
  apply grid_exact_reconstruct hN
  intro k hk
  rw [fourierT_sum,if_neg (fun h : k ∈ disk J => hk (mem_filter.mp h).1)]

theorem waves_spec (hN : J ≤ N) (p : RealMode → ℝ) (k : Frequency) :
    spec (waves J N p) k = if k ∈ disk J then assemble 0 p k else 0 := by
  rw [spec,waves_ext hN,fourierT_sum]

theorem waves_read (hN : J ≤ N) (p : RealMode → ℝ) (hi : i ∈ cut J) :
    read (spec (waves J N p)) i = p i := by
  rw [RealMode.read,waves_spec hN,if_pos (mem_disk.mpr (by rw [freqLen_neg]; exact mem_cut.mp hi))]
  exact congrFun (read_assemble 0 p) i

theorem waves_pair (hN : J ≤ N) (p q : RealMode → ℝ) :
    dot (waves J N p) (waves J N q) = ∑ i ∈ cut J, p i * q i := by
  rw [dot_waves hN]
  exact sum_congr rfl fun _ hi => by rw [waves_read hN _ hi]

theorem waves_two (hN : J ≤ N) (p : RealMode → ℝ) :
    two (waves J N p)^2 = ∑ i ∈ cut J, p i ^ 2 := by
  rw [two_sq,waves_pair hN]
  simp only [sq]

end Kawasaki.Energy

