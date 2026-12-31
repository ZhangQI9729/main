import Kawasaki.WeakMaximal
import Kawasaki.ExponentialBound

/-! §3 e:marttail for a bounded predictable marked integral.
Both signs are covered by a single nonnegative martingale. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {x C V θ : ℝ}

theorem bernstein_parameter (hx : 0 < x) (hc : 0 < C) (hv : 0 < V) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ*C ≤ 1 ∧ min (x^2/V) (x/C) / 16 ≤ θ*(x/2) - θ^2*V := by
  let θ := min (x/(4*V)) (1/C)
  have h0 : 0 ≤ θ := le_min (by positivity) (by positivity)
  have hl : θ ≤ x/(4*V) := min_le_left _ _
  have hu : θ ≤ 1/C := min_le_right _ _
  refine ⟨θ,h0,(le_div_iff₀ hc).mp hu,?_⟩
  have he := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < 4*V)).mp hl) h0
  have hh : min (x^2/V) (x/C) ≤ 4*θ*x := by
    unfold θ
    rcases le_total (x/(4*V)) (1/C) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_of_eq (by field_simp))
    rw [min_eq_right h]
    apply (min_le_right _ _).trans
    field_simp
    linarith
  linarith

namespace Chain
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I] [Nonempty S]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → S} {F : Marked Ω I}
    {a b : ℝ}
    (h : Chain ℓ μ X) (label : S → S → I)
    (hf : PredictableMark h.past a F) (hb : MarkBound F C) (hr : ℓ.Runs a)
    (hab : a ≤ b) (hv : ∀ᵐ w ∂μ, J.variation X label F a b w ≤ V)
include hf hb hr hab hv

theorem chernoff_peak (hc : 0 ≤ C) (hθ : 0 ≤ θ) (hθ' : θ*C ≤ 1) (hx : 0 ≤ x) :
    μ.real {w | x < peak (h.compensated label F a) a b w} ≤ 2*exp (-(θ*x-θ^2*V)) := by
  let M := h.compensated label F a
  let L := fun θ => h.exponential label F θ a
  have hm := h.compensated_adapted label hf hb.localEnvelope hr
  have hl := h.exponential_martingale label hf hb hr θ
  have hk := h.exponential_martingale label hf hb hr (-θ)
  have he : ∀ t ∈ Set.Icc a b, ∀ᵐ w ∂μ, x < |M t w| →
      exp (θ*x-θ^2*V) ≤ (L θ + L (-θ)) t w := by
    intro t ht
    filter_upwards [hv] with w hw hh
    have hs := mul_le_mul_of_nonneg_left hh.le hθ
    rcases le_total 0 (M t w) with hu|hu
    · rw [abs_of_nonneg hu] at hs
      exact (exp_le_exp.mpr (sub_le_sub hs le_rfl)).trans
        ((h.exp_lower label hf hb (by rwa [abs_of_nonneg hθ]) ht w hw).trans
          (le_add_of_nonneg_right (exp_pos _).le))
    rw [abs_of_nonpos hu,mul_neg,← neg_mul] at hs
    have hb' := h.exp_lower label hf hb (θ := -θ) (by rwa [abs_neg,abs_of_nonneg hθ]) ht w hw
    rw [neg_sq] at hb'
    exact (exp_le_exp.mpr (sub_le_sub hs le_rfl)).trans
      (hb'.trans (le_add_of_nonneg_left (exp_pos _).le))
  have hu := weak_maximal hm (hl.add hk) he (h.comp_regular label hc hb hf b) hab hx
    (exp_pos _).le (Eventually.of_forall fun w => add_nonneg (exp_pos _).le (exp_pos _).le)
  rw [Pi.add_apply,integral_add' (hl.integrable b) (hk.integrable b),
    h.exponential_mean label hf hb hr θ hab,h.exponential_mean label hf hb hr (-θ) hab] at hu
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  simpa only [one_add_one_eq_two] using hu

theorem marttail (hc : 0 < C) (hv' : 0 < V) (hx : 0 < x) :
    μ.real {w | x ≤ peak (h.compensated label F a) a b w} ≤
      2*exp (-(min (x^2/V) (x/C) / 16)) := by
  obtain ⟨θ,hθ,hk,he⟩ := bernstein_parameter hx hc hv'
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg he)) (by norm_num : (0:ℝ)≤2))
  apply le_trans _ (h.chernoff_peak label hf hb hr hab hv hc.le hθ hk (half_pos hx).le)
  exact measureReal_mono fun w hw => (half_lt_self hx).trans_le hw

end Chain
end Kawasaki.JumpSystem

