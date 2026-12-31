import Kawasaki.AuxBracket
import Kawasaki.ChemicalBound

/-! §4. Uniform pointwise error of the unit-rate approximation, and
the three contributions to the actual bracket before time integration. -/
open Real Finset
noncomputable section
namespace Kawasaki.Kac
variable {I : Type*} [Fintype I] [Nonempty I] (k : Kac I) (β : ℝ) (σ : Config I)

theorem auxMass_small (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) :
    |k.auxMass β σ - Fintype.card I / 4| ≤ Fintype.card I * k.targetSize σ / 4 := by
  unfold auxMass
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← sub_div,
    sub_right_comm,sub_self,zero_sub,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,spin_abs,one_mul]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ)
    (fun x _ => k.auxTarget_small β σ hβ hσ x)

theorem auxProduct_small (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (x y : I) :
    |k.auxProb β σ x (-1)*k.auxProb β σ y 1 - 1/4| ≤ 3*k.targetSize σ/4 := by
  have hx := k.auxTarget_small β σ hβ hσ x
  have hy := k.auxTarget_small β σ hβ hσ y
  have hp : |k.auxTarget β σ x * k.auxTarget β σ y| ≤ k.targetSize σ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (k.auxTarget_abs β σ y).le).trans hx
  rw [auxProb,auxProb]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,
    (abs_le.mp hy).2,(abs_le.mp hp).1,(abs_le.mp hp).2]

theorem proposal_small (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2)
    (x y : I) (hx : σ x = true) (hy : σ y = false) :
    |Fintype.card I*k.proposal β σ x y - 1| ≤ k.targetSize σ / auxFloor := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hb := k.auxMass_pos β σ
  have hm := k.auxMass_small β σ hβ hσ
  have ha := mul_le_mul_of_nonneg_left (k.auxProduct_small β σ hβ hσ x y) hn.le
  rw [← abs_of_nonneg hn.le,← abs_mul,abs_of_nonneg hn.le] at ha
  simp only [proposal,auxSend,auxRecv,hx,hy,Bool.false_eq_true,if_true,if_false]
  rw [← mul_div_assoc,div_sub_one hb.ne',abs_div,abs_of_pos hb]
  apply le_trans _ (div_le_div_of_nonneg_left (mul_nonneg hn.le (k.targetSize_nonneg σ))
    (mul_pos hn auxFloor_pos) (k.auxMass_bounds β σ hβ hσ).1 |>.trans
    (le_of_eq (mul_div_mul_left _ _ hn.ne')))
  apply div_le_div_of_nonneg_right _ hb.le
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hm).1,(abs_le.mp hm).2,(abs_le.mp ha).1,(abs_le.mp ha).2]

def rateDeviation (κ : ℝ) :=
  k.targetSize σ / auxFloor + rateCost * (κ + 1/Fintype.card I)

theorem rateDeviation_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ k.rateDeviation σ κ :=
  add_nonneg (div_nonneg (k.targetSize_nonneg σ) auxFloor_pos.le)
    (mul_nonneg rateCost_pos.le (by positivity))

variable [DecidableEq I]

theorem auxRate_small (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2)
    (x y : I) (hx : σ x = true) (hy : σ y = false) :
    |Fintype.card I*k.auxRate β σ x y - 1| ≤ k.rateDeviation σ (k.K x y) := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have he := k.proposal_small β σ hβ hσ x y hx hy
  have hb := mul_le_mul_of_nonneg_left (k.loss_bound β σ hβ hσ x y) hn.le
  rw [← mul_assoc,mul_div_cancel₀ _ hn.ne',loss] at hb
  have hl := mul_le_mul_of_nonneg_left (k.auxRate_le β σ x y) hn.le
  unfold rateDeviation
  have hh := mul_nonneg rateCost_pos.le (add_nonneg (k.nonneg x y)
    (show (0:ℝ) ≤ 1 / Fintype.card I by positivity))
  exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩

theorem auxBracket_error (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2)
    {κ : ℝ} (hκ : 0 ≤ κ) (hK : ∀ x y, k.K x y ≤ κ) {Q : ℝ} (hQ : 0 ≤ Q)
    (u : I → ℝ) (hu : ∑ x, u x = 0) :
    |k.auxBracket β Q σ u - 2*Q*(∑ x, u x^2)| ≤
      2*Q*(4*k.rateDeviation σ κ + |spinMean σ|)*(∑ x, u x^2) +
      2*Q/Fintype.card I*(∑ x, spin σ x*u x)^2 := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hb := k.auxBracket_comp σ u β Q hQ (k.rateDeviation_nonneg σ hκ)
    (fun x y hx hy => (k.auxRate_small β σ hβ hσ x y hx hy).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hK x y) le_rfl) rateCost_pos.le))) hu
  rw [allowed_pair_sq u σ hu] at hb
  have hm : |∑ x, spin σ x*u x^2| ≤ ∑ x, u x^2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    simp [abs_mul]
  have hc : |2*Q*spinMean σ*(∑ x, spin σ x*u x^2)| ≤ 2*Q* |spinMean σ| * (∑ x, u x^2) := by
    rw [abs_mul,abs_mul (2*Q),abs_of_nonneg (show 0 ≤ 2*Q by positivity)]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hr : 0 ≤ 2*Q/Fintype.card I*(∑ x, spin σ x*u x)^2 := by positivity
  rw [show 4*Q/Fintype.card I * ((Fintype.card I:ℝ)/2*(∑ x, u x^2) -
      (mag σ:ℝ)/2*(∑ x, spin σ x*u x^2) + (∑ x, spin σ x*u x)^2/2) =
      2*Q*(∑ x, u x^2) - 2*Q*spinMean σ*(∑ x, spin σ x*u x^2) +
        2*Q/Fintype.card I*(∑ x, spin σ x*u x)^2 by
          unfold spinMean; field_simp; ring] at hb
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hc).2]

end Kawasaki.Kac
