import Kawasaki.SteinTransform

/-! Differentiation along a bounded-speed curve of Fourier frequencies,
with only first moments of the random variables. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Chaos
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r θ : ι → ℝ} {X : Ω → ι → ℝ} {g : ι → Ω → ℝ} {i : ι} {t : ℝ}

open Complex (I)

theorem wave_deriv {a b : ℝ → ι → ℝ} (ha : ∀ i, HasDerivAt (fun s => a s i) (b t i) t)
    (x : ι → ℝ) : HasDerivAt (fun s => wave (a s) x)
      (∑ i, (b t i:ℂ)*I*((x i:ℂ)*wave (a t) x)) t := by
  have h : HasDerivAt (fun s => linearForm (a s) x) (linearForm (b t) x) t := by
    simp only [form_apply,lin]
    exact HasDerivAt.fun_sum fun i _ => (ha i).mul_const (x i)
  convert (h.ofReal_comp.mul_const I).cexp using 1
  simp only [wave,charWave,form_apply,lin,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cf_deriv (hx : Measurable X) (hi : ∀ i, Integrable (fun z => X z i) P)
    {a b : ℝ → ι → ℝ} (ha : ∀ t i, HasDerivAt (fun s => a s i) (b t i) t)
    {C : ι → ℝ} (hb : ∀ t i, |b t i| ≤ C i) (t : ℝ) :
    HasDerivAt (fun s => cf P X (a s))
      (∑ i, (b t i:ℂ)*I*moment P X (a t) (fun z => X z i)) t := by
  let D (s : ℝ) (i : ι) (z : Ω) :=
    (b s i:ℂ)*I*((X z i:ℂ)*wave (a s) (X z))
  have hd (s i) : Integrable (D s i) P :=
    (moment_int hx (a s) (hi i)).const_mul _
  have hsum (s) : Integrable (fun z => ∑ i, D s i z) P :=
    integrable_finset_sum _ fun i _ => hd s i
  have hu : Integrable (fun z => ∑ i, C i * |X z i|) P :=
    integrable_finset_sum _ fun i _ => (hi i).abs.const_mul _
  have hle (z : Ω) (s : ℝ) : ‖∑ i, D s i z‖ ≤ ∑ i, C i * |X z i| := by
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [D,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,wave_norm,mul_one]
    exact mul_le_mul_of_nonneg_right (hb s i) (abs_nonneg _)
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => wave (a s) (X z)) (F' := fun s z => ∑ i, D s i z)
    (x₀ := t) univ_mem (Eventually.of_forall fun s => (wave_int (P := P) hx (a s)).aestronglyMeasurable)
    (wave_int hx (a t)) (hsum t).aestronglyMeasurable
    (ae_of_all _ fun z s _ => hle z s) hu
    (ae_of_all _ fun z s _ => wave_deriv (ha s) (X z))).2
  rw [integral_finset_sum _ (fun i _ => hd t i)] at ht
  simpa only [D,integral_const_mul,cf,moment] using ht

end Kawasaki.Reversal
