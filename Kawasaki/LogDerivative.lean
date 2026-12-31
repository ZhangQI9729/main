import Kawasaki.TranslateDensity

/-! Characteristic identities with a logarithmic derivative imply
a finite shift identity. Here the score is the *negative* derivative
of the log density relative to Lebesgue measure in that coordinate. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}

open Complex (I)
open Chaos (linearForm form_apply lin)
variable {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ] {S : Finset J}

structure LogDerivative (μ : Measure (J → ℝ)) (i : J) (G : (J → ℝ) → ℝ) : Prop where
  meas : Measurable G
  int : Integrable G μ
  char : ∀ (S : Finset J) (hi : i ∈ S) (θ : S → ℝ),
    moment μ S.restrict θ G = (θ ⟨i,hi⟩:ℂ)*I*cf μ S.restrict θ

theorem restricted_shift (hi : i ∈ S) (θ : S → ℝ) (t : ℝ) (x : J → ℝ) :
    wave θ (S.restrict (shift i t x)) = charWave (t*θ ⟨i,hi⟩) * wave θ (S.restrict x) := by
  have he : linearForm θ (S.restrict (shift i t x)) =
      t*θ ⟨i,hi⟩ + linearForm θ (S.restrict x) := by
    simp only [form_apply,lin,Finset.restrict,shift,mul_add,Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (f := fun j : S => θ j * if j.val = i then t else 0)
      (⟨i,hi⟩ : S)]
    · simp; ring
    · intro j _ hj
      rw [if_neg (fun h => hj (Subtype.ext h)),mul_zero]
    · simp
  rw [wave,he,charWave_add]; rfl

namespace LogDerivative
variable (h : LogDerivative μ i G)
include h

omit [IsProbabilityMeasure μ] in
theorem shifted_deriv (hi : i ∈ S) (θ : S → ℝ) (a t : ℝ) :
    HasDerivAt (fun s => cf μ (S.restrict ∘ shift i (s*a)) θ)
      (moment μ (S.restrict ∘ shift i (t*a)) θ (fun x => a * G x)) t := by
  let c := θ ⟨i,hi⟩
  have he (s : ℝ) : cf μ (S.restrict ∘ shift i (s*a)) θ =
      charWave (s*a*c)*cf μ S.restrict θ := by
    simp only [cf,Function.comp_apply,restricted_shift hi,integral_const_mul,c]
  have hd : moment μ (S.restrict ∘ shift i (t*a)) θ (fun x => a*G x) =
      ((a:ℂ)*charWave (t*a*c)) * moment μ S.restrict θ G := by
    rw [moment,moment,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Function.comp_apply,restricted_shift hi,Complex.ofReal_mul,c]
    ring
  simp_rw [he,hd,h.char S hi]
  convert (((((hasDerivAt_id' t).mul_const a).mul_const c).ofReal_comp.mul_const I).cexp.mul_const
    (cf μ S.restrict θ)) using 1
  simp only [charWave,c,Complex.ofReal_mul,one_mul]
  ring

theorem integrated_char (hi : i ∈ S) (θ : S → ℝ) (a : ℝ) :
    cf μ (S.restrict ∘ shift i a) θ - cf μ S.restrict θ =
      moment (μ.prod unitTime) (fun z => S.restrict (shift i (z.2*a) z.1)) θ
        (fun z => a * G z.1) := by
  let Z (t : ℝ) := S.restrict ∘ shift i (t*a)
  have hm : Measurable (fun z : (J → ℝ) × ℝ => Z z.2 z.1) :=
    S.measurable_restrict.comp ((shift_joint i).comp
      (show Measurable (fun z : (J → ℝ) × ℝ => (z.1,z.2*a)) from
        measurable_fst.prodMk (measurable_snd.mul_const a)))
  have he := transport_transform (Z := Z) hm (h.int.const_mul a)
    (fun r t => h.shifted_deriv hi r a t) θ
  simpa only [Z,one_mul,zero_mul,show shift i 0 = id from funext (shift_zero i),
    Function.comp_id,Function.comp_apply] using he

end LogDerivative
end Kawasaki.Reversal
