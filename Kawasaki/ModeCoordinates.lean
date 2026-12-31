import Kawasaki.RealModes

/-! The real sine and cosine coefficients give Borel coordinates
for the full real spectrum at a specified constant mode. -/
open MeasureTheory Real
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
namespace RealMode

def read (u : Spectrum) (i : RealMode) := (phase i.2 * u (-i.1.val)).re

theorem read_cont (i : RealMode) : Continuous (fun u => read u i) :=
  Complex.continuous_re.comp (continuous_const.mul (continuous_apply _))

theorem view {ρ : Plane → ℝ} {H : Cutoff ρ} {s : ℝ} (x : Little H s) (i : RealMode) :
    (probe i).view H s x = read (coeff H s x) i := by
  simp only [Probe.view,probe,polyPair,Finset.sum_singleton,read]

def pairValue (v : RealMode → ℝ) (k : HalfWave) : ℂ :=
  ((v (k,false)/√2:ℝ):ℂ) - ((v (k,true)/√2:ℝ):ℂ) * Complex.I

theorem pairValue_cont (k : HalfWave) : Continuous (fun v => pairValue v k) := by
  unfold pairValue
  fun_prop

theorem read_pair {u : Spectrum} (hu : RealSpectrum u) (k : HalfWave) :
    pairValue (read u) k = u k.val := by
  have hp : √2 ≠ 0 := by positivity
  apply Complex.ext <;> simp [pairValue,read,phase,hu k.val,Complex.mul_re,Complex.mul_im]
  field_simp

open Classical in
def assemble (z : ℂ) (v : RealMode → ℝ) (k : Frequency) : ℂ :=
  if h : PositiveFreq k then pairValue v ⟨k,h⟩
  else if h : PositiveFreq (-k) then conj (pairValue v ⟨-k,h⟩)
  else z

theorem assemble_cont : Continuous (fun x : ℂ × (RealMode → ℝ) => assemble x.1 x.2) := by
  apply continuous_pi
  intro k
  unfold assemble
  split
  · exact (pairValue_cont _).comp continuous_snd
  · split
    · exact Complex.continuous_conj.comp ((pairValue_cont _).comp continuous_snd)
    · exact continuous_fst

theorem assemble_read {u : Spectrum} (hu : RealSpectrum u) :
    assemble (u 0) (read u) = u := by
  funext k
  unfold assemble
  split
  · exact read_pair hu _
  · rename_i h
    split
    · rw [read_pair hu]
      exact (congrArg conj (hu k)).trans (starRingEnd_self_apply _)
    · rename_i h'
      have hk := (frequency_cases k).resolve_right (not_or.mpr ⟨h,h'⟩)
      rw [hk]

end RealMode
end Kawasaki
