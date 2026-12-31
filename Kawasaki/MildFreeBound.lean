import Kawasaki.MildFreeScale

/-! The two initial singularities in the martingale-to-energy argument, with a common estimate at intermediate exponents. -/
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

theorem free_bound (h : Cutoff ρ) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, b ∈ Icc (0:ℝ) 1 → a+1/8 = 4*b →
      ∀ (u : Spectrum) (B : ℝ), u 0 = 0 → BesovBound ρ roughOrder u B →
        ∀ t, 0 < t → BesovBound ρ a (heat 0 (ν*t) u) (C*B*(ν/2)^(-b)*t^(-b)) := by
  obtain ⟨C,hC,hk⟩ := heat_bound h 0
  refine ⟨C,hC,fun a b hb ha u B hu hu' t ht j => ?_⟩
  have hB := hu'.nonneg
  rw [blockSize]
  refine (mul_le_mul_of_nonneg_left (hk j _ (mul_pos hν ht).le u (Or.inl hu) _ hu')
    (weight_pos a j).le).trans ?_
  calc
    _ = C * B * (dyadicWeight a j * heatCost 0 j (ν*t) * dyadicWeight (1/8) j) := by ring
    _ ≤ C * B * ((ν/2)^(-b)*t^(-b)) := mul_le_mul_of_nonneg_left (free_scale hν ht hb ha j)
      (mul_nonneg hC.le hB)
    _ = _ := by ring

theorem free_exponents (h : Cutoff ρ) (hν : 0 < ν) (hu : u 0 = 0)
    (hb : BesovBound ρ roughOrder u B) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ t : ℝ, 0 < t →
      BesovBound ρ (5/4) (heat 0 (ν*t) u) (C*t^(-(11:ℝ)/32)) ∧
      BesovBound ρ (1/2) (heat 0 (ν*t) u) (D*t^(-(5:ℝ)/32)) := by
  obtain ⟨K,hK,hk⟩ := free_bound h hν
  have hB := hb.nonneg
  refine ⟨K*B*(ν/2)^(-((11:ℝ)/32)),K*B*(ν/2)^(-((5:ℝ)/32)),by positivity,by positivity,
    fun t ht => ?_⟩
  rw [neg_div,neg_div]
  exact ⟨hk _ (11/32) (by norm_num) (by norm_num) _ _ hu hb t ht,
    hk _ (5/32) (by norm_num) (by norm_num) _ _ hu hb t ht⟩

end Kawasaki.Comparison

