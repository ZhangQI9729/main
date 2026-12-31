import Kawasaki.WickShiftPath

/-! A fixed-block estimate retaining all powers of the covariance error before summing the blocks. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p r j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → Grid N → ℝ} {s : ℝ}
omit [IsProbabilityMeasure P] in
theorem row_to_site (h : ∀ (v : Torus) (c : ℂ), ‖c‖ ≤ 1 →
    Integrable (fun z => evaluate (row N ρ j c v) (F z) ^ (2*p)) P ∧
    (∫ z, evaluate (row N ρ j c v) (F z) ^ (2*p) ∂P) ≤ R)
     (H : Cutoff ρ) (hf : Measurable F)
    (v : Torus) :
    Integrable (fun z => ‖tile ρ j (F z) v‖^(2*p)) P ∧
    (∫ z, ‖tile ρ j (F z) v‖^(2*p) ∂P) ≤ 2^(2*p)*(R+R) := by
  let g (c : ℂ) (z : Ω) := evaluate (row N ρ j c v) (F z) ^ (2*p)
  have hb (z : Ω) : ‖tile ρ j (F z) v‖ ^ (2*p) ≤
      2^(2*p)*(g 1 z + g (-Complex.I) z) := by
    have he (c : ℂ) : g c z = |(c * tile ρ j (F z) v).re|^(2*p) := by
      unfold g
      rw [row_eval H,(even_two_mul p).pow_abs]; rfl
    rw [he,he]
    apply le_trans _ (Refresh.sum_power (abs_nonneg _) (abs_nonneg _) _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa using Complex.norm_le_abs_re_add_abs_im (tile ρ j (F z) v)
  obtain ⟨h₁,h₁'⟩ := h v 1 (by simp)
  obtain ⟨h₂,h₂'⟩ := h v (-Complex.I) (by simp)
  have hi := (h₁.add h₂).const_mul ((2:ℝ)^(2*p))
  simp only [Pi.add_apply] at hi
  have hf' : Measurable (fun z => tile ρ j (F z) v) :=
    ((continuous_eval_const v).comp (tile_cont ρ j N)).measurable.comp hf
  have hu : Integrable (fun z => ‖tile ρ j (F z) v‖^(2*p)) P :=
    hi.mono' (hf'.norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖tile ρ j (F z) v‖^(2*p))]; exact hb z)
  refine ⟨hu,(integral_mono hu hi hb).trans ?_⟩
  rw [integral_const_mul,integral_add h₁ h₂]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁' h₂') (by positivity)

omit [IsProbabilityMeasure P] in
theorem row_to_tile (h : ∀ (v : Torus) (c : ℂ), ‖c‖ ≤ 1 →
    Integrable (fun z => evaluate (row N ρ j c v) (F z) ^ (2*p)) P ∧
    (∫ z, evaluate (row N ρ j c v) (F z) ^ (2*p) ∂P) ≤ R)
     (H : Cutoff ρ) (hf : Measurable F)
    (hJ : SamplingAt J) (hp : 0 < p) (hR : 0 ≤ R) :
    Integrable (fun z => ‖tile ρ j (F z)‖^(2*p)) P ∧
    (∫ z, ‖tile ρ j (F z)‖^(2*p) ∂P) ≤ sampleCost p J * R * dyadicWeight 2 j := by
  have hn : 0 < ((2*p:ℕ):ℝ) := by positivity
  have ht := hJ.moment (f := fun z => tile ρ j (F z)) hn
    ((tile_cont _ _ _).norm.measurable.comp hf)
    (Eventually.of_forall fun z => tile_support H _ _)
    (by simpa only [Real.rpow_natCast] using fun v => (row_to_site h H hf v).1)
    (B := 2^(2*p)*(R+R))
    (by simpa only [Real.rpow_natCast] using fun v => (row_to_site h H hf v).2)
  simp only [Real.rpow_natCast] at ht
  refine ⟨ht.1,ht.2.trans ?_⟩
  have hw := weight_pos 2 j
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sample_count J j)
    (by positivity : 0 ≤ (2:ℝ)^(2*p))) (by positivity)).trans_eq
  rw [sampleCost]
  ring

end Kawasaki.Chaos

