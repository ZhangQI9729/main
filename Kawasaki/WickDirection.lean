import Kawasaki.WickExpansion
import Kawasaki.ReverseModes

/-! The first-order coefficients are the actual real Fourier
coordinates, with both signs of each frequency accounted for. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode Quadratic
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {J n : ℕ} {i : RealMode}


theorem read_integral (f : C(Torus,ℂ)) (g : Torus → ℝ) (i : RealMode)
    (hf : ∀ v, (g v : ℂ) = f v) :
    RealMode.read (fourierT f) i = ∫ v, g v * value i v ∂haarTorus := by
  have hi : Integrable (fun v => phase i.2 * (f v * charT i.1.val v)) haarTorus :=
    (continuous_const (y := phase i.2) |>.mul (f.continuous.mul (charT i.1.val).continuous)
     ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [RealMode.read,fourierT,charT_neg,starRingEnd_self_apply]
  rw [← integral_const_mul]
  refine (integral_re hi).symm.trans (integral_congr_ae (ae_of_all _ fun v => ?_))
  change (phase i.2 * (f v * charT i.1.val v)).re = _
  rw [← hf,mul_left_comm,Complex.re_ofReal_mul]
  rfl

theorem sharp_read (H : Cutoff ρ) (s D M : ℝ) (m J : ℕ) (x : Modes) (i : RealMode) :
    coordinates H s (Chaos.power H s D m true J (assemble M x)) i =
      ∫ v, Kawasaki.H m (M+series (cut J) x v) (counterterm D J) * value i v ∂haarTorus := by
  rw [coordinates_eq,Chaos.power_coeff,Chaos.wickPoly,Chaos.disk_truncation,Chaos.disk_variance]
  exact read_integral _ _ _ (fun v => hermiteT_real (projection J M x v).symm _ _)

def cutEnergy (M D : ℝ) (m J : ℕ) (x : Modes) := sharpEnergy D m J (assemble M x)

theorem cut_four (H : Cutoff ρ) (s D M : ℝ) (hi : i ∈ cut J) (x : Modes) :
    Quartic (line (cutEnergy M D 4 J) i x) ∧
    first (line (cutEnergy M D 4 J) i x) =
      4*coordinates H s (Chaos.power H s D 3 true J (assemble M x)) i := by
  rw [sharp_read]
  obtain ⟨a,c,d,e,h⟩ := expand_four (X := fun v => M+series (cut J) x v)
    (Y := value i) (continuous_const.add (series_cont _ _)) (torusWave_cont _ _)
    (counterterm D J)
  let b := 4*∫ v, Kawasaki.H 3 (M+series (cut J) x v) (counterterm D J) * value i v ∂haarTorus
  have he (t : ℝ) : line (cutEnergy M D 4 J) i x t = a+b*t+c*t^2+d*t^3+e*t^4 := by
    simp only [line,cutEnergy,sharpEnergy,projection,Complex.ofReal_re,series_shift x hi,
      ← add_assoc]
    exact h t
  exact ⟨⟨a,b,c,d,e,he⟩,first_polynomial he⟩

theorem cut_two (D M : ℝ) (hi : i ∈ cut J) (x : Modes) :
    Quartic (line (cutEnergy M D 2 J) i x) ∧
    first (line (cutEnergy M D 2 J) i x) = 2*x i := by
  let a := M^2 + square (weight D) (cut J) x
  have he (t : ℝ) : line (cutEnergy M D 2 J) i x t =
      a+(2*x i)*t+1*t^2+0*t^3+0*t^4 := by
    rw [line,cutEnergy,sharp_two]
    unfold a square
    rw [← Finset.sum_erase_add _ _ hi,← Finset.sum_erase_add (cut J)
      (fun j => x j ^ 2 - weight D j) hi,shift_self]
    have hh (j : RealMode) (hj : j ∈ (cut J).erase i) :
        shift i t x j ^ 2 - weight D j = x j ^ 2 - weight D j := by
      rw [shift_other (Finset.mem_erase.mp hj).1]
    rw [Finset.sum_congr rfl hh]
    ring
  exact ⟨⟨a,_,_,_,_,he⟩,first_polynomial he⟩

end Kawasaki.Reversal

