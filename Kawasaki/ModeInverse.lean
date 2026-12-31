import Kawasaki.ModeCutoff

/-! Coordinates and real structure of the Gaussian reference field. -/
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate NNReal ENNReal
noncomputable section
namespace Kawasaki
variable {D a d ν A M : ℝ} {k : Frequency} {i : RealMode}
namespace RealMode

theorem neg_half (k : HalfWave) : ¬ PositiveFreq (-k.val) :=
  fun h => k.no_pair ⟨-k.val,h⟩ (add_neg_cancel k.val)

theorem assemble_pos (z : ℂ) (x : RealMode → ℝ) (k : HalfWave) :
    assemble z x k.val = pairValue x k := by
  rw [assemble,dif_pos k.property]

theorem assemble_neg (z : ℂ) (x : RealMode → ℝ) (k : HalfWave) :
    assemble z x (-k.val) = conj (pairValue x k) := by
  simp [assemble,neg_half k,k.property]

theorem assemble_zero (z : ℂ) (x : RealMode → ℝ) : assemble z x 0 = z := by
  simp [assemble,PositiveFreq]

theorem assemble_real (M : ℝ) (x : RealMode → ℝ) : RealSpectrum (assemble M x) := by
  intro k
  rcases frequency_cases k with rfl|hk|hk
  · simp [assemble_zero]
  · rw [assemble_neg _ _ ⟨_,hk⟩,assemble_pos _ _ ⟨_,hk⟩]
  · have hh := assemble_neg (M:ℂ) x ⟨_,hk⟩
    simp only [neg_neg] at hh
    rw [assemble_pos _ _ ⟨_,hk⟩,hh,starRingEnd_self_apply]

theorem read_assemble (z : ℂ) (x : RealMode → ℝ) : read (assemble z x) = x := by
  funext i
  obtain ⟨k,b⟩ := i
  have hp : √2 ≠ 0 := by positivity
  cases b <;> simp [read,assemble_neg,phase,pairValue,Complex.mul_re,Complex.mul_im]
    <;> field_simp

theorem read_meas : Measurable read := (continuous_pi (fun i => read_cont i)).measurable

end RealMode
end Kawasaki
