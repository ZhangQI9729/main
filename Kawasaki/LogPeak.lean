import Kawasaki.NoisePeak
import Kawasaki.RefreshThreshold

/-! Extract logarithmic polynomial moments from a polynomial
bound on the exponential moment. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ}

def rawCost := 2 * (1+1/auxFloor+4*envelope)

theorem raw_pos : 0 < rawCost := by
  have := auxFloor_pos
  have := envelope_pos
  unfold rawCost; positivity

theorem peakCost_bound (N : ℕ) (V : ℝ) :
    peakCost N V ≤ rawCost * (Fintype.card (Grid N):ℝ)^3 * exp (mgfCost*V+1) := by
  have hn : (1:ℝ) ≤ Fintype.card (Grid N) := by exact_mod_cast Fintype.card_pos
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hn (n := 2)) (spatial_pos N V).le
  rw [_root_.one_mul] at hh
  unfold peakCost exitCost speed rawCost
  apply (add_le_add hh le_rfl).trans_eq
  unfold spatialCost
  ring

def costFactor (T : ℝ) := rawCost+7+mgfCost*T

theorem factor_pos (hT : 0 ≤ T) : 0 < costFactor T := by
  have := raw_pos
  have := mgfCost_pos
  unfold costFactor; positivity

theorem peakCost_exp (N : ℕ) (T : ℝ) :
    peakCost N (T*width N) ≤ exp (costFactor T * width N) := by
  apply (peakCost_bound _ _).trans
  have hn : 0 < (Fintype.card (Grid N):ℝ) := by positivity
  apply (log_le_iff_le_exp (by have := raw_pos; positivity)).mp
  rw [log_mul (by have := raw_pos; positivity) (Real.exp_pos _).ne',
    log_mul raw_pos.ne' (by positivity),log_pow,width_log,log_exp,costFactor]
  push_cast
  have hh := Real.log_le_sub_one_of_pos raw_pos
  have ha := le_mul_of_one_le_right raw_pos.le (width_one N)
  unfold width at *
  linarith [abs_nonneg (log (mesh N))]

theorem pow_threshold {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (p : ℕ) :
    x^p ≤ (2*b)^p + 2^p*(p.factorial:ℝ)*exp (-b)*exp x := by
  rcases le_total x (2*b) with hl|hl
  · exact (pow_le_pow_left₀ hx hl p).trans (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  have he := (div_le_iff₀ (by positivity : (0:ℝ) < p.factorial)).mp
    (Real.pow_div_factorial_le_exp _ (by positivity : (0:ℝ) ≤ x/2) p)
  have hh : exp (x/2) ≤ exp (-b)*exp x := by rw [← exp_add,exp_le_exp]; linarith
  calc
    x^p = 2^p * (x/2)^p := by rw [← mul_pow]; ring_nf
    _ ≤ 2^p*((exp (-b)*exp x)*p.factorial) := mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_right hh (by positivity))) (by positivity)
    _ = _ := by ring

def logMoment (T : ℝ) (p : ℕ) := (2*costFactor T)^p + 2^p*(p.factorial:ℝ)

theorem logMoment_pos (hT : 0 ≤ T) (p : ℕ) : 0 < logMoment T p := by
  have := factor_pos hT
  unfold logMoment; positivity

theorem log_bound (hT : 0 ≤ T) (hu : ∀ w, 0 ≤ U w) (hm : Measurable U)
    (hi : Integrable (fun w => exp (U w)) μ)
    (he : (∫ w, exp (U w) ∂μ) ≤ peakCost N (T*width N)) (p : ℕ) :
    Integrable (fun w => U w^p) μ ∧
    (∫ w, U w^p ∂μ) ≤ logMoment T p * width N^p := by
  let b := costFactor T * width N
  have hb : 0 ≤ b := mul_nonneg (factor_pos hT).le (zero_le_one.trans (width_one N))
  let A := 2^p*(p.factorial:ℝ)*exp (-b)
  have hh : Integrable (fun w => (2*b)^p + A*exp (U w)) μ :=
    (integrable_const _).add (hi.const_mul _)
  have hx : Integrable (fun w => U w^p) μ := hh.mono'
    (hm.pow_const _).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hu w) _)]
      exact pow_threshold (hu w) hb p)
  refine ⟨hx,(integral_mono hx hh (fun w => pow_threshold (hu w) hb p)).trans ?_⟩
  erw [integral_add (integrable_const _) (hi.const_mul A),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (he.trans (peakCost_exp N T)) (by unfold A; positivity))).trans
  change (2*b)^p + A*exp b ≤ _
  unfold A
  rw [mul_assoc _ (exp _),← exp_add,neg_add_cancel,exp_zero,mul_one,logMoment,add_mul]
  exact add_le_add (by unfold b; rw [← mul_assoc,mul_pow])
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (width_one _)))

end Kawasaki.Auxiliary
