import Kawasaki.MildForcedBound
import Kawasaki.BesovCompact
import Kawasaki.TraceSpace

/-! Coordinate continuity of the Duhamel term up to time zero by an integrating factor. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

theorem convolution_cont (ht : 0 ≤ T) (hi : ∀ k, Integrable (fun r => F r k) (timeLaw T))
    (ν : ℝ) : Continuous (fun t : Window T => convolution ν t F) := by
  refine continuous_pi fun k => ?_
  let b := ν*omega k^2
  let G (r : ℝ) := (exp (b*r):ℂ)*F r k
  have hp := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hi k)
  have hj : IntervalIntegrable G volume 0 T :=
    hp.continuousOn_mul (by fun_prop : ContinuousOn (fun r => (exp (b*r):ℂ)) (uIcc 0 T))
  have hl : IntegrableOn G (uIcc 0 T) volume := by
    rw [uIcc_of_le ht]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hj
  have hc := intervalIntegral.continuousOn_primitive_interval hl
  rw [uIcc_of_le ht] at hc
  have he (t : Window T) : convolution ν t F k =
      -(omega k:ℂ) * ((exp (-b*t.val):ℂ) * ∫ r in (0:ℝ)..t.val, G r) := by
    rw [convolution,intervalIntegral.integral_of_le t.property.1]
    apply congrArg (-(omega k:ℂ) * ·)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    rw [show G r = _ from rfl,← mul_assoc,← Complex.ofReal_mul,← exp_add,relax]
    rw [show -b*t.val+b*r = -(ν*omega k^2)*(t.val-r) by unfold b; ring]
  exact (continuous_const.mul ((by fun_prop : Continuous (fun t : Window T =>
    (exp (-b*t.val):ℂ))).mul (continuousOn_iff_continuous_restrict.mp hc))).congr
      (fun t => (he t).symm)

theorem continuous_field {I : Type} [TopologicalSpace I] {v : I → Spectrum}
    (H : Cutoff ρ) (hba : b < a) (hv : Continuous v)
    (hb : ∀ i, BesovBound ρ a (v i) B) :
    ∃ Y : C(I,Little H b), ∀ i, coeff H b (Y i) = v i ∧ ‖Y i‖ ≤ B := by
  let g (i : I) : besovBall ρ a B := ⟨v i,hb i⟩
  have hg : Continuous g := hv.subtype_mk (fun i => hb i)
  refine ⟨⟨_,(includeBall_cont H hba B).comp hg⟩,fun i => ?_⟩
  have he : coeff H b (includeBall H hba B (g i)) = v i := includeBall_coeff H hba _
  exact ⟨he,little_of_bound H (v := includeBall H hba B (g i)) (by rw [he]; exact (hb i).weaker hba.le)⟩

end Kawasaki.Comparison

