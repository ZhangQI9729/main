import Kawasaki.RowGaussian

/-! Normalization of test rows. Both the Gaussian variance and the
actual noise ignore the constant mode. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}

theorem mass_smul (u : Grid N → ℝ) (s : ℝ) : mass (s • u) = |s| * mass u := by
  simp [mass,mul_sum,abs_mul]

theorem mass_sum {ι : Type} (s : Finset ι) (g : ι → Grid N → ℝ) :
    mass (∑ i ∈ s, g i) ≤ ∑ i ∈ s, mass (g i) := by
  unfold mass
  rw [sum_comm (s := s)]
  simp only [sum_apply]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

theorem mass_center (u : Grid N → ℝ) : mass (centerVec u) ≤ 2*mass u := by
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  apply (sum_le_sum (s := univ) fun x _ => abs_sub (u x)
    ((∑ y, u y)/Fintype.card (Grid N))).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,abs_div,abs_of_pos hn,
    mul_div_cancel₀ _ hn.ne',two_mul (mass u)]
  exact add_le_add le_rfl (abs_sum_le_sum_abs _ _)

theorem evaluate_smul (s : ℝ) (u y : Grid N → ℝ) :
    evaluate (s • u) y = s*evaluate u y := by simp [evaluate,mul_sum,mul_assoc]

theorem evaluate_sum {ι : Type} (s : Finset ι) (g : ι → Grid N → ℝ) (y : Grid N → ℝ) :
    evaluate (∑ i ∈ s, g i) y = ∑ i ∈ s, evaluate (g i) y := by
  simp only [evaluate,sum_apply,sum_mul]
  rw [sum_comm]

theorem eval_center (u : Grid N → ℝ) (hy : ∑ x, y x = 0) :
    evaluate (centerVec u) y = evaluate u y := by
  simp [evaluate,centerVec,sub_mul,sum_sub_distrib,← mul_sum,hy]

theorem covariance_center (K : Kac (Grid N)) (Q θ : ℝ) (u : Grid N → ℝ) :
    covariance K Q θ (centerVec u) = covariance K Q θ u := by
  apply sum_congr rfl
  intro i hi
  by_cases hi' : i = 0
  · simp [hi',Kac.auxVariance]
  have hi'' : index N i ≠ 0 := fun he => hi' (index_injective (mem_freqBox.mp hi)
    (by simp [InBox]) (by simpa [index] using he))
  have he : symbol (centerVec u) (index N i) = symbol u (index N i) := by
    simp only [symbol,centerVec,Complex.ofReal_sub,sub_mul,sum_sub_distrib,← mul_sum,mode_sum,
      if_neg hi'',mul_zero,sub_zero]
  rw [Chaos.intensity,he]; rfl

theorem covariance_smul (K : Kac (Grid N)) (Q θ s : ℝ) (u : Grid N → ℝ) :
    covariance K Q θ (s • u) = s^2*covariance K Q θ u := by
  have he (i : Grid N) : symbol (s • u) i = (s:ℂ)*symbol u i := by
    simp [symbol,mul_sum,mul_assoc]
  simp only [covariance,Chaos.intensity,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_sum,mul_assoc]

theorem normalPower_scale (s t : ℝ) (p : ℕ) :
    normalPower p (s^2*t) = s^p * normalPower p t := by
  induction p using Nat.twoStepInduction with
  | zero => simp [normalPower]
  | one => simp [normalPower]
  | more p ih _ =>
    simp only [normalPower,ih,pow_add]
    ring

omit [IsProbabilityMeasure P] in
theorem Steady.normalize (h : Steady K β θ Q δ m P) (s : ℝ) (u : Grid N → ℝ) (p : ℕ) :
    discrepancy P K δ Q p (s • centerVec u) = s^p * discrepancy P K δ Q p u := by
  rw [discrepancy,covariance_smul,covariance_center,normalPower_scale,
    discrepancy,mul_sub]
  congr 1
  rw [rowMoment,rowMoment,moment,moment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.center] with w hw
  rw [project,project,evaluate_smul,noise,eval_center u (fluct_center K δ w.1 hw),mul_pow]

theorem Rough.arbitrary (a : Critical K β Q δ m c B D r C)
    (h : Rough K β Q δ m B D r P) (hR : 0 < R) (hu : mass u ≤ R) (p : ℕ) :
    |discrepancy P K δ Q p u| ≤ (2*R)^p * (momentCost B c D r p*δ*width N^(p+1)) := by
  have hr : 0 < 2*R := by positivity
  have hv : (2*R)⁻¹ • centerVec u ∈ ball N := by
    refine ⟨by simp [← mul_sum,centerVec_sum],?_⟩
    rw [mass_smul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact (mass_center u).trans (by linarith)
  have he := Rough.gaussian_moments a h p _ hv
  rw [h.normalize,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hr),inv_pow,
    inv_mul_le_iff₀ (pow_pos hr p)] at he
  exact he

end Kawasaki.Auxiliary
