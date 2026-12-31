import Kawasaki.EnergyCubeIntegral

/-! Reinstating the prescribed mean in the smooth field and its L⁴ representative. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {a d : ℝ} {φ₁ : ℕ → ℕ}

theorem projected_constant (H : Cutoff ρ) (hJ : 0 < J) (M : ℝ) (v : Torus) :
    projectedField ρ M J 0 v = (M:ℂ) := by
  rw [projectedField,lowPass,trigSum_eval,Finset.sum_eq_single_of_mem 0 (by
    rw [mem_freqBox]
    simp [InBox])]
  · rw [cutSpectrum,H.one (by positivity : (0:ℝ) < J) (by simp),spectrum_mean]
    simp
  intro k _ hk
  have hz : spectrum M 0 k = 0 := by
    rw [spectrum,assemble_ne hk]
    unfold assemble
    split
    · simp [pairValue,amplitudes]
    split <;> simp [pairValue,amplitudes]
  simp [cutSpectrum,hz]

theorem projected_shift (H : Cutoff ρ) (hJ : 0 < J) (M : ℝ) (p : Phase) (v : Torus) :
    projectedField ρ M J p v = ((M + lowReal ρ J p v : ℝ):ℂ) := by
  have he := spectrum_split M 0 p
  rw [zero_add] at he
  rw [projectedField,he,lowPass_split,ContinuousMap.add_apply,Complex.ofReal_add,
    lowReal_eq H]
  exact congrArg (· + low ρ J p v) (projected_constant H hJ M v)

theorem projected_one (H : Cutoff ρ) (hJ : 0 < J) : projectedField ρ 1 J 0 = 1 := by
  ext1 v
  rw [projected_constant H hJ,Complex.ofReal_one,ContinuousMap.one_apply]

def constant4 (M : ℝ) : Space4 :=
  ContinuousMap.toLp 4 haarTorus ℝ (ContinuousMap.const Torus M)

theorem projected_ae (H : Cutoff ρ) (hJ : 0 < J) (M : ℝ) (p : Phase) :
    ∀ᵐ v ∂haarTorus, ((constant4 M + profile ρ J p) v : ℂ) = projectedField ρ M J p v := by
  filter_upwards [Lp.coeFn_add (constant4 M) (profile ρ J p),
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 4) haarTorus (ContinuousMap.const Torus M),
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 4) haarTorus (lowReal ρ J p)] with v h hv hu
  rw [h,Pi.add_apply,constant4,profile,hv,hu,projected_shift H hJ]; rfl

end Kawasaki.Energy

