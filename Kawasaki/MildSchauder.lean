import Kawasaki.MildContinuity

/-! A continuous C^{5/4}-valued Duhamel path from an L⁸ space-time bound, including its zero initial value. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

theorem schauder (H : Cutoff ρ) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, ∀ ht : 0 ≤ T, ∀ {F : ℝ → Spectrum} {f : ℝ → ℝ},
      (∀ k, Integrable (fun r => F r k) (timeLaw T)) → MemLp f 8 (timeLaw T) →
      (∀ r, BesovBound ρ roughOrder (F r) (f r)) →
      ∃ Y : C(Window T,Little H (5/4)), Y ⟨0,le_rfl,ht⟩ = 0 ∧
        ‖Y‖ ≤ C*eighth f T ∧ ∀ t : Window T,
          coeff H (5/4) (Y t) = convolution ν t F ∧ ‖Y t‖ ≤ C*eighth f t := by
  obtain ⟨C,hC,h⟩ := forced_bound H hν
  refine ⟨C,hC,?_⟩
  intro T ht F f hi hf hb
  have time_le {r : ℝ} (hr : r ≤ T) : timeLaw r ≤ timeLaw T :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hr) le_rfl
  have hc (t : Window T) := h t.property.1 (fun k => (hi k).mono_measure (time_le t.property.2))
    (hf.mono_measure (time_le t.property.2)) hb
  have hn (t : Window T) : BesovBound ρ (11/8) (convolution ν t F) (C*eighth f T) :=
    fun j => (hc t j).trans (mul_le_mul_of_nonneg_left (eighth_mono hf t.property.2) hC.le)
  obtain ⟨Y,hy⟩ := continuous_field H (by norm_num : (5:ℝ)/4 < 11/8)
    (convolution_cont ht hi ν) hn
  refine ⟨Y,?_,(ContinuousMap.norm_le _ (mul_nonneg hC.le (eighth_nonneg _ _))).mpr
    (fun t => (hy t).2),fun t => ⟨(hy t).1,?_⟩⟩
  · apply coeff_injective H (5/4)
    have he : coeff H (5/4) 0 = 0 := by simpa only [sub_self] using coeff_sub H (5/4) 0 0
    rw [(hy _).1,he]
    funext k
    simp [convolution]
  · apply little_of_bound H
    rw [(hy t).1]
    exact (hc t).weaker (by norm_num)

theorem heat_cont (m : ℕ) (ν : ℝ) (u : Spectrum) :
    Continuous (fun t : ℝ => heat m (ν*t) u) := by
  unfold heat
  exact continuous_pi fun k => by fun_prop

end Kawasaki.Comparison

