import Kawasaki.Sampling

/-! The random version of e:sampling, including integrability of the
spatial supremum. No independence between the point evaluations is used. -/
open MeasureTheory Finset Real
noncomputable section
namespace Kawasaki
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m M : ℕ} {q B : ℝ} {f : Ω → C(Torus,ℂ)}

theorem SamplingAt.moment (h : SamplingAt m) (hq : 0 < q)
    (hf : Measurable (fun ω => ‖f ω‖)) (hc : ∀ᵐ ω ∂μ, covers (freqBox M) (fourierT (f ω)))
    (hi : ∀ v : Torus, Integrable (fun ω => ‖f ω v‖^q) μ)
    (hb : ∀ v : Torus, (∫ ω, ‖f ω v‖^q ∂μ) ≤ B) :
    Integrable (fun ω => ‖f ω‖^q) μ ∧
    (∫ ω, ‖f ω‖^q ∂μ) ≤ 2^q * Fintype.card (Grid (sampleSize m M)) * B := by
  let g (x : Grid (sampleSize m M)) (ω : Ω) := ‖f ω (gridPoint x)‖^q
  have hgi (x) (_ : x ∈ univ) : Integrable (g x) μ := hi (gridPoint x)
  have hg := (integrable_finset_sum _ hgi).const_mul ((2:ℝ)^q)
  have hle : (fun ω => ‖f ω‖^q) ≤ᵐ[μ] (fun ω => 2^q * ∑ x, g x ω) :=
    hc.mono fun _ hω => h.power hω hq
  have hint : Integrable (fun ω => ‖f ω‖^q) μ := by
    apply hg.mono' (hf.pow_const q).aestronglyMeasurable
    filter_upwards [hle] with ω hω
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖f ω‖^q)]
    exact hω
  refine ⟨hint,(integral_mono_ae hint hg hle).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ hgi,mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hb (gridPoint x)) (by positivity)

theorem SamplingAt.moment_scale (h : SamplingAt m) {C J : ℝ} (hC : 0 ≤ C) (hJ : 1 ≤ J)
    (hq : 1 ≤ q) (hB : 0 ≤ B) (hf : Measurable (fun ω => ‖f ω‖))
    (hc : ∀ᵐ ω ∂μ, ∀ k, C*J < freqLen k → fourierT (f ω) k = 0)
    (hi : ∀ v : Torus, Integrable (fun ω => ‖f ω v‖^q) μ)
    (hb : ∀ v : Torus, (∫ ω, ‖f ω v‖^q ∂μ) ≤ B^q) :
    Integrable (fun ω => ‖f ω‖^q) μ ∧
    (∫ ω, ‖f ω‖^q ∂μ)^(1/q) ≤ 2 * ((8*m*(C+2)+1:ℝ)^2)^(1/q) * J^(2/q) * B := by
  have hq' : 0 < q := by linarith
  have hj : 0 < J := by linarith
  have hs : ∀ᵐ ω ∂μ, covers (freqBox ⌈C*J⌉₊) (fourierT (f ω)) := by
    filter_upwards [hc] with ω hω
    intro k hk
    exact hω k (lt_of_not_ge fun hlen =>
      hk (mem_freqBox.mpr (inBox_of_freqLen (hlen.trans (Nat.le_ceil _)))))
  obtain ⟨hint,ht⟩ := h.moment hq' hf hs hi hb
  have hU := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sampleSize_bound m hC hJ) (by positivity)) (by positivity))
  refine ⟨hint,(Real.rpow_le_rpow (by positivity) hU (by positivity : 0 ≤ 1/q)).trans ?_⟩
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_mul hB,
    mul_one_div_cancel hq'.ne',Real.rpow_one,Real.rpow_one,← Real.rpow_natCast_mul hj.le]
  push_cast
  rw [mul_one_div,← mul_assoc]

end Kawasaki
