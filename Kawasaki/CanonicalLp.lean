import Kawasaki.UniformGibbs
import Kawasaki.Canonical

/-! The actual Lᵖ norm on the canonical probability space and the iterated upper limit in the extended half-line. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
variable {a d b s p D : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {f : ∀ n, Config (Grid (size n)) → Grid (size n) → ℝ} {j : ℕ}
    {M A : ℝ} {F : Plane → ℝ} {g R : ℝ}

theorem Kac.canonical_eLpNorm {N : ℕ} (k : Kac (Grid N)) (β : ℝ) (m : ℤ)
    (hv : |m| ≤ (Fintype.card (Grid N) : ℤ)) (hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2])
    {E : Type} [NormedAddCommGroup E] (X : Config (Grid N) → E) (hr : 0 < p) :
    eLpNorm X (ENNReal.ofReal p) (k.canonical β m hv hp).toMeasure =
      ENNReal.ofReal ((∑ σ, k.gibbs β m σ * ‖X σ‖^p)^p⁻¹) := by
  have hi : Integrable X (k.canonical β m hv hp).toMeasure := Integrable.of_finite
  obtain ⟨B,hB⟩ := (Set.finite_range fun σ => ‖X σ‖).bddAbove
  have he : MemLp X (ENNReal.ofReal p) (k.canonical β m hv hp).toMeasure :=
    MemLp.of_bound hi.aestronglyMeasurable B (ae_of_all _ fun σ => hB (mem_range_self σ))
  rw [← ofReal_lpNorm he,lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top hi.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le,k.canonical_integral]

theorem StaticApproximation.elp_limit (h : StaticApproximation H size K β m D d b C j)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]) (hs : 0 < s) (hr : 1 ≤ p) :
    Tendsto (fun J => limsup (fun n => eLpNorm
      (fun σ => extendField H (-s) ((K n).wickError ρ D d b (C n) j J σ))
      (ENNReal.ofReal p) ((K n).canonical (β n) (m n) (hv n) (hp n)).toMeasure) atTop)
        atTop (𝓝 0) := by
  have hpos := zero_lt_one.trans_le hr
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases he : ε = ⊤
  · exact Eventually.of_forall fun J => le_top.trans_eq he.symm
  have hδ := ENNReal.toReal_pos hε.ne' he
  filter_upwards [h s hs p hr (ε.toReal ^ p) (by positivity)] with J hJ
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hJ] with n hn
  rw [Kac.canonical_eLpNorm _ _ _ _ _ _ hpos,ENNReal.ofReal_le_iff_le_toReal he]
  apply (Real.rpow_le_rpow (Finset.sum_nonneg fun σ _ =>
    mul_nonneg ((K n).gibbs_nonneg _ _ _) (Real.rpow_nonneg (norm_nonneg _) _))
    hn (by positivity : 0 ≤ p⁻¹)).trans
  rw [← Real.rpow_mul hδ.le,mul_inv_cancel₀ hpos.ne',Real.rpow_one]

end Kawasaki

