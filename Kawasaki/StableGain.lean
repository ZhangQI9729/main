import Kawasaki.StableForce

/-! A finite look-back bound for the infinite-past response, and
the summable total spectral gain of the nonlinear forcing. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
variable {B A d b M ζ ρ a : ℝ} {p : ℕ}
    (h : Chain (K.auxStationary β hQ m hm hp) μ X)
    (k : Scale K β θ Q δ m c B)

theorem truncate_response {u : ℝ → ℝ} (ha : 0 < a) (hm : Measurable u)
    (hu : ∀ r, |u r| ≤ C) (hb : 0 ≤ A) (h : ∀ r ∈ Set.Ioc s t, |u r| ≤ A) (hst : s ≤ t) :
    |pastExp a u t| ≤ exp (a*(s-t))*(C/a) + A/a := by
  rw [pastExp_split ha hm hu s t]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (exp_pos _),intervalIntegral.integral_of_le hst]
  refine add_le_add (mul_le_mul_of_nonneg_left (pastExp_abs ha hu _) (exp_pos _).le) ?_
  let v := (Set.Ioc s t).indicator u
  have hv (r) : |v r| ≤ A := by
    by_cases hr : r ∈ Set.Ioc s t
    · simpa only [v,Set.indicator_of_mem hr] using h r hr
    simpa only [v,Set.indicator_of_notMem hr,abs_zero] using hb
  have he := pastExp_abs ha hv t
  have hi : pastExp a v t = ∫ r in Set.Ioc s t, exp (a*(r-t))*u r := by
    rw [pastExp,← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine ae_of_all _ fun r => ?_
    by_cases hr : r ∈ Set.Ioc s t
    · simp only [v,Set.indicator_of_mem hr,Set.indicator_of_mem (Set.mem_Iic.mpr hr.2)]
    by_cases ht : r ∈ Set.Iic t <;> simp [v,Set.indicator,hr,ht]
  rwa [hi] at he

include k

theorem envelope_gain (hi : i ∈ freqBox N) (hne : i ≠ 0) :
    |K.symbol (index N i)| / K.auxDecay Q θ i ≤ Refresh.envelope K Q θ i / Q := by
  let u := K.symbol (index N i)
  have hq := k.hQ
  have hd := k.stable _ hi hne
  have h₀ : 0 < 1-θ*u := pos_of_mul_pos_right hd hq.le
  have he : (1-θ*u) * Refresh.envelope K Q θ i = (1-θ*u) * |u| + 2*u^2 := by
    change (1-θ*u)*(|u|+2*Q*K.auxVariance Q θ i) = _
    rw [Kac.auxVariance,if_neg hne,Kac.auxDecay]
    change (1-θ*u)*(|u|+2*Q*(u^2/(Q*(1-θ*u)))) = _
    field_simp
  have hu : θ*u*|u| ≤ 2*u^2 := by
    have hx : θ*u ≤ 2*|u| := (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right k.linear (abs_nonneg _)))
    rw [← sq_abs,sq,← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  rw [div_le_div_iff₀ hd hq,Kac.auxDecay,mul_comm (Refresh.envelope _ _ _ _),mul_assoc,
    mul_comm _ Q]
  apply mul_le_mul_of_nonneg_left _ hq.le
  change |u| ≤ (1-θ*u)*_
  rw [he]; linarith

theorem gain_sum :
    (∑ j : Directions N, |K.symbol (index N j.1.val)| / decay K Q θ j) ≤ 6*B*width N := by
  have hq := k.hQ
  have hw := width_one N
  have hB := k.hB
  let f := fun i => Refresh.envelope K Q θ i
  calc
    _ ≤ ∑ j : Directions N, f j.1.val / Q := sum_le_sum fun j _ =>
      envelope_gain k (mem_erase.mp j.1.property).2 (mem_erase.mp j.1.property).1
    _ = 2 * (∑ i ∈ (freqBox N).erase 0, f i)/Q := by
      rw [← sum_div,Fintype.sum_prod_type]
      simp only [Fintype.sum_bool,← two_mul,← mul_sum]
      erw [sum_attach ((freqBox N).erase 0) f]
    _ ≤ 2 * (∑ i ∈ freqBox N, f i)/Q := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) ?_) (by norm_num)) hq.le
      exact fun i hi _ => add_nonneg (abs_nonneg _)
        (mul_nonneg (by positivity) (k.point _ (mem_freqBox.mp hi)).1)
    _ ≤ _ := by
      unfold f
      rw [envelope_sum,div_le_iff₀ hq]
      apply (mul_le_mul_of_nonneg_left (add_le_add k.symbols
        (mul_le_mul_of_nonneg_left k.trace (show 0 ≤ 2*Q by positivity))) (by norm_num : (0:ℝ)≤2)).trans
      nlinarith [mul_le_mul_of_nonneg_left hw (mul_pos hB hq).le]

end Kawasaki.Auxiliary
