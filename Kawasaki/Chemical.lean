import Kawasaki.Tanh
import Kawasaki.HeatBath

/-! §3. The instantaneous chemical potential is determined by the total
spin. Its definition is extended by zero at the two saturated sectors. -/
open Real Finset
noncomputable section
namespace Kawasaki
variable {I : Type*} [Fintype I]

def spinMean (σ : Config I) : ℝ := (mag σ : ℝ) / Fintype.card I

@[simp] theorem spinMean_exch [DecidableEq I] (x y : I) (σ : Config I) :
    spinMean (exch x y σ) = spinMean σ := by rw [spinMean,mag_exch,spinMean]

theorem atanh_nonneg {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) : 0 ≤ atanh x := by
  apply tanh_strict.le_iff_le.mp
  rw [tanh_zero,tanh_atanh (by rwa [abs_of_nonneg hx])]
  exact hx

theorem atanh_half : atanh (1/2) ≤ 1 := by
  rw [atanh,show (1+1/2)/(1-1/2:ℝ) = 3 by norm_num]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

namespace Kac
variable (k : Kac I) (β : ℝ) (σ : Config I)

def spinResponse (θ : ℝ) := ∑ x, tanh (β*k.field σ x + θ)

theorem spinResponse_cont : Continuous (k.spinResponse β σ) :=
  continuous_finset_sum _ fun _ _ => tanh_cont.comp (continuous_const.add continuous_id)

theorem field_beta (x : I) : |β*k.field σ x| ≤ |β| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (k.field_bound σ x)

variable [Nonempty I]

theorem spinResponse_increasing : StrictMono (k.spinResponse β σ) := by
  intro θ η he
  exact sum_lt_sum_of_nonempty univ_nonempty fun _ _ => tanh_strict (add_lt_add_right he _)

theorem chemical_exists (hσ : |spinMean σ| < 1) :
    ∃ θ : ℝ, |θ| ≤ |β| + atanh |spinMean σ| ∧ k.spinResponse β σ θ = (mag σ : ℝ) := by
  let A := atanh |spinMean σ|
  let B := |β| + A
  have hc : (0:ℝ) < Fintype.card I := by positivity
  have he : ∑ _ : I, spinMean σ = (mag σ : ℝ) := by
    rw [sum_const,card_univ,nsmul_eq_mul,spinMean,mul_div_cancel₀ _ hc.ne']
  have ht : tanh A = |spinMean σ| := tanh_atanh (by rwa [abs_abs])
  have ha : 0 ≤ A := atanh_nonneg (abs_nonneg _) hσ
  have hb : 0 ≤ B := add_nonneg (abs_nonneg _) ha
  have hl (x : I) : tanh (β*k.field σ x + -B) ≤ spinMean σ := by
    have hd := (abs_le.mp (k.field_beta β σ x)).2
    apply (tanh_strict.monotone (show β*k.field σ x + -B ≤ -A by unfold B; linarith)).trans
    rw [tanh_neg, ht]; exact neg_abs_le _
  have hu (x : I) : spinMean σ ≤ tanh (β*k.field σ x + B) := by
    have hd := (abs_le.mp (k.field_beta β σ x)).1
    apply (le_abs_self _).trans
    rw [← ht]
    exact tanh_strict.monotone (by unfold B; linarith)
  have hs : (mag σ : ℝ) ∈ Set.Icc (k.spinResponse β σ (-B)) (k.spinResponse β σ B) :=
    ⟨(sum_le_sum (fun i _ => hl i)).trans_eq he,he.symm.trans_le (sum_le_sum fun i _ => hu i)⟩
  obtain ⟨θ,hθ,ht⟩ := intermediate_value_Icc (neg_le_self hb)
    (k.spinResponse_cont β σ).continuousOn hs
  exact ⟨θ,abs_le.mpr hθ,ht⟩

def chemical : ℝ := if hσ : |spinMean σ| < 1 then (k.chemical_exists β σ hσ).choose else 0

def auxArgument (x : I) := β*k.field σ x + k.chemical β σ
def auxTarget (x : I) := tanh (k.auxArgument β σ x)

theorem chemical_eq (hσ : |spinMean σ| < 1) :
    k.spinResponse β σ (k.chemical β σ) = (mag σ : ℝ) := by
  rw [chemical,dif_pos hσ]
  exact (k.chemical_exists β σ hσ).choose_spec.2

theorem chemical_unique (hσ : |spinMean σ| < 1) {θ : ℝ}
    (hθ : k.spinResponse β σ θ = (mag σ : ℝ)) : θ = k.chemical β σ :=
  (k.spinResponse_increasing β σ).injective (hθ.trans (k.chemical_eq β σ hσ).symm)

theorem auxTarget_sum (hσ : |spinMean σ| < 1) :
    ∑ x, k.auxTarget β σ x = ∑ x, spin σ x :=
  (k.chemical_eq β σ hσ).trans (mag_real σ)

theorem chemical_abs (hσ : |spinMean σ| < 1) :
    |k.chemical β σ| ≤ |β| + atanh |spinMean σ| := by
  rw [chemical,dif_pos hσ]
  exact (k.chemical_exists β σ hσ).choose_spec.1

theorem chemical_bound (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) : |k.chemical β σ| ≤ 3 := by
  have hm : |spinMean σ| < 1 := by linarith
  have he : atanh |spinMean σ| ≤ atanh (1/2) := by
    apply tanh_strict.le_iff_le.mp
    rw [tanh_atanh (by rwa [abs_abs]),tanh_atanh (by norm_num)]
    exact hσ
  linarith [k.chemical_abs β σ hm,atanh_half]

theorem auxArgument_bound (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (x : I) :
    |k.auxArgument β σ x| ≤ 5 :=
  (abs_add_le _ _).trans (by linarith [k.field_beta β σ x,k.chemical_bound β σ hβ hσ])

end Kac
end Kawasaki
