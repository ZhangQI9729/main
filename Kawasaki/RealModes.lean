import Kawasaki.Probe

/-! An explicit real Fourier system, one sine and one cosine for each
opposite pair of nonzero lattice frequencies. -/
open MeasureTheory Real
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki

def PositiveFreq (k : Frequency) : Prop := 0 < k.1 ∨ (k.1 = 0 ∧ 0 < k.2)

abbrev HalfWave := {k : Frequency // PositiveFreq k}
abbrev RealMode := HalfWave × Bool

theorem frequency_cases (k : Frequency) : k = 0 ∨ PositiveFreq k ∨ PositiveFreq (-k) := by
  rcases k with ⟨x,y⟩
  simp only [PositiveFreq,Prod.fst_neg,Prod.snd_neg,Prod.mk_eq_zero]
  omega

theorem HalfWave.no_pair (k l : HalfWave) : k.val + l.val ≠ 0 := by
  have hk := k.property
  have hl := l.property
  intro e
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  simp only [PositiveFreq,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at *
  omega

theorem HalfWave.nonzero (k : HalfWave) : k.val ≠ 0 := by
  intro e
  exact k.no_pair k (by rw [e,zero_add])

theorem HalfWave.positive (k : HalfWave) : 0 < omega k.val := by
  rw [omega_eq]
  have hk := k.property
  rcases hk with h|⟨_,h⟩ <;> positivity

namespace RealMode

def phase (b : Bool) : ℂ := if b then -(√2:ℝ)*Complex.I else (√2:ℝ)

def probe (i : RealMode) : Probe := ⟨{i.1.val},fun _ => phase i.2⟩
def value (i : RealMode) := torusWave i.1.val (phase i.2)
def rate (i : RealMode) := omega i.1.val

theorem rate_pos (i : RealMode) : 0 < rate i := i.1.positive

theorem mean (i : RealMode) : ∫ v, value i v ∂haarTorus = 0 := by
  rw [value,torusWave_mean,if_neg i.1.nonzero]

theorem pair (i j : RealMode) :
    wavePair i.1.val j.1.val (phase i.2) (phase j.2) = if i = j then 1 else 0 := by
  simp only [wavePair,if_neg (i.1.no_pair j.1),sub_eq_zero,add_zero]
  rcases i with ⟨k,b⟩
  rcases j with ⟨l,d⟩
  by_cases h : k = l
  · subst l
    cases b <;> cases d <;> norm_num [phase,Complex.mul_re,Real.mul_self_sqrt]
  · have hn : k.val ≠ l.val := fun e => h (Subtype.ext e)
    simp [h,hn]

theorem orthonormal (i j : RealMode) :
    ∫ v, value i v * value j v ∂haarTorus = if i = j then 1 else 0 := by
  rw [value,value,torusWave_int,pair]

theorem energy (i j : RealMode) (a d : ℝ) :
    (probe i).energy (probe j) a d = if i = j then 1/(a*d^2)*rate i else 0 := by
  simp only [Probe.energy,probe,gradientPair_eq,Finset.sum_singleton,pair]
  split
  · subst j; rw [mul_one]; rfl
  · simp

end RealMode
end Kawasaki
