import Kawasaki.WaveDerivative

/-! Direct differentiation of the exact finite-dimensional Gaussian
transform gives the reference integration-by-parts identity. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Chaos
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r θ : ι → ℝ} {X : Ω → ι → ℝ} {g : ι → Ω → ℝ} {i : ι} {t : ℝ}

open Complex (I)

theorem gaussian_cf (hu : ∀ i, 0 ≤ u i) (θ : ι → ℝ) :
    cf (normalProduct u) id θ = Complex.exp (((-(∑ i, (θ i)^2 * u i)/2 : ℝ):ℂ)) := by
  classical
  have he := normalProduct_transform hu (linearForm θ)
  simp only [charFunDual_apply,form_dual] at he
  simpa only [cf,wave,charWave,id_eq,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_neg] using he

theorem normal_lp (u : ι → ℝ) (i : ι) : AllLp (normalProduct u) (fun x => x i) :=
  fun p hp => (memLp_id_gaussianReal' p hp).comp_measurePreserving
    (measurePreserving_eval (fun i => gaussianReal 0 (u i).toNNReal) i)

theorem gaussian_ibp (hu : ∀ i, 0 ≤ u i) (θ : ι → ℝ) (i : ι) :
    moment (normalProduct u) id θ (fun x => x i) =
      (u i:ℂ) * ((θ i:ℂ) * I * cf (normalProduct u) id θ) := by
  classical
  let b : ι → ℝ := fun j => if j = i then 1 else 0
  let a (t : ℝ) (j : ι) := θ j + t*b j
  have ha (t : ℝ) (j : ι) : HasDerivAt (fun s => a s j) (b j) t := by
    simpa [a] using ((hasDerivAt_id' t).mul_const (b j)).const_add (θ j)
  have h₁ := cf_deriv (P := normalProduct u) (X := id) measurable_id
    (fun j => (normal_lp u j).integrable) (b := fun _ => b) ha
    (C := fun j => |b j|) (fun _ _ => le_rfl) 0
  have hv : HasDerivAt (fun t => ∑ j, (a t j)^2 * u j) (2 * θ i * u i) 0 := by
    have hb := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      ((ha 0 j).pow 2).mul_const (u j))
    simpa [a,b,ite_mul,mul_ite] using hb
  have h₂ := (hv.neg.div_const 2).ofReal_comp.cexp
  simp_rw [gaussian_cf hu] at h₁
  have h₀ : a 0 = θ := by ext; simp [a]
  have he := h₁.unique h₂
  simp only [b,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,h₀,id_eq,Pi.neg_apply] at he
  rw [← gaussian_cf hu] at he
  push_cast at he
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [he]
  ring_nf
  rw [Complex.I_sq]
  ring

end Kawasaki.Reversal
