import Kawasaki.ConvolutionPairs

/-! Single-mode time regularity, with the exact growth order in the cutoff radius. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate

theorem Realization.complex_moment (h : Realization ξ a d M hν Z) (ha : 0 < a) (hd : 0 < d)
    {s t : Window T} (hst : s.val ≤ t.val) (k : Frequency) (p : ℕ) :
    (∫ w, ‖Z w t k-Z w s k‖^(2*p) ∂P)
      ≤ 2*(2*(p:ℝ)*(1/(a*d^2)*omega k))^p * (t.val-s.val)^p := by
  rcases frequency_cases k with rfl|hk|hk
  · have h0 (w) : ‖Z w t 0 - Z w s 0‖ = 0 := by rw [h.mean,h.mean,sub_self,norm_zero]
    cases p with
    | zero => norm_num
    | succ p =>
      have ht := sub_nonneg.mpr hst
      have hω := omega_nonneg 0
      simp only [h0,zero_pow (by positivity : 2*(p+1) ≠ 0),integral_zero]
      positivity
  · refine le_trans (le_of_eq ?_) (pair_moment ξ ha hd hν hst ⟨k,hk⟩ p)
    apply integral_congr_ae
    filter_upwards [h.at_time t,h.at_time s] with w ht hs
    rw [ht,hs,assemble_pos _ _ ⟨k,hk⟩,assemble_pos _ _ ⟨k,hk⟩]
  · have he := pair_moment ξ ha hd hν hst ⟨-k,hk⟩ p
    rw [show omega (⟨-k,hk⟩ : HalfWave).val = omega k by rw [omega_len,omega_len]; simp] at he
    refine le_trans (le_of_eq ?_) he
    apply integral_congr_ae
    filter_upwards [h.at_time t,h.at_time s] with w ht hs
    have hn (v : RealMode → ℝ) : assemble M v k = conj (pairValue v ⟨-k,hk⟩) := by
      simpa only [neg_neg] using assemble_neg (M:ℂ) v ⟨-k,hk⟩
    rw [ht,hs,hn,hn,← map_sub,Complex.norm_conj]

theorem Realization.increments (h : Realization ξ a d M hν Z) (ha : 0 < a) (hd : 0 < d) :
    Wick.ModeIncrements P Z := by
  intro p _
  refine ⟨2*(2*(p:ℝ)*(1/(a*d^2)*(4*π^2*8^2)))^p,by positivity,?_⟩
  intro n k hk s t hst
  refine (h.complex_moment ha hd hst k p).trans ?_
  have he := freqLen_box (mem_freqBox.mp hk)
  push_cast at he
  have hf : freqLen k ≤ 8*(2:ℝ)^n := by linarith
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr hst) p)
  rw [mul_assoc (2:ℝ) (_^p),pow_mul ((2:ℝ)^n),← mul_pow]
  have := omega_nonneg k
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  rw [omega_len]
  have hl := freqLen_nonneg k
  calc
    _ ≤ 2*(p:ℝ)*(1/(a*d^2)*(4*π^2*(8*(2:ℝ)^n)^2)) := by gcongr
    _ = _ := by ring

end Kawasaki.Convolution

