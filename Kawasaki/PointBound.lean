import Kawasaki.ChaosRows
import Kawasaki.RefreshBesov

/-! Transfer from scalar row estimates to the continuous supremum of
each block on the torus. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → Grid N → ℝ} {s : ℝ}

def PointBound (P : Measure Ω) (ρ : Plane → ℝ) (F : Ω → Grid N → ℝ) (p : ℕ) (R : ℝ) :=
  ∀ (j : ℕ) (v : Torus) (c : ℂ), ‖c‖ ≤ 1 →
    Integrable (fun z => evaluate (row N ρ j c v) (F z) ^ (2*p)) P ∧
    (∫ z, evaluate (row N ρ j c v) (F z) ^ (2*p) ∂P) ≤ R * dyadicWeight 2 j

def tile (ρ : Plane → ℝ) (j : ℕ) (f : Grid N → ℝ) :=
  block ρ j (fourierT (extension (fun x => (f x:ℂ))))

theorem tile_cont (ρ : Plane → ℝ) (j N : ℕ) : Continuous (tile (N := N) ρ j) := by
  apply (block_cont _ _).comp (continuous_pi fun k => ?_)
  simp_rw [extension_coeff]
  split
  · unfold dft rawFT
    fun_prop
  · exact continuous_const

theorem tile_support (H : Cutoff ρ) (j : ℕ) (f : Grid N → ℝ) :
    covers (freqBox (2^(j+1))) (fourierT (tile ρ j f)) :=
  H.block_support _ _

omit [IsProbabilityMeasure P] in
theorem PointBound.point (h : PointBound P ρ F p R) (H : Cutoff ρ) (hf : Measurable F)
    (j : ℕ) (v : Torus) :
    Integrable (fun z => ‖tile ρ j (F z) v‖^(2*p)) P ∧
    (∫ z, ‖tile ρ j (F z) v‖^(2*p) ∂P) ≤ 2^(2*p)*(R+R)*dyadicWeight 2 j := by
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
  obtain ⟨h₁,h₁'⟩ := h j v 1 (by simp)
  obtain ⟨h₂,h₂'⟩ := h j v (-Complex.I) (by simp)
  have hi := (h₁.add h₂).const_mul ((2:ℝ)^(2*p))
  simp only [Pi.add_apply] at hi
  have hf' : Measurable (fun z => tile ρ j (F z) v) :=
    ((continuous_eval_const v).comp (tile_cont ρ j N)).measurable.comp hf
  have hu : Integrable (fun z => ‖tile ρ j (F z) v‖^(2*p)) P :=
    hi.mono' (hf'.norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖tile ρ j (F z) v‖^(2*p))]; exact hb z)
  refine ⟨hu,(integral_mono hu hi hb).trans ?_⟩
  rw [integral_const_mul,integral_add h₁ h₂,mul_assoc,add_mul R]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁' h₂') (by positivity)

end Kawasaki.Chaos
