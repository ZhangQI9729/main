import Kawasaki.LittleSpace

/-! Recover continuous Fourier coordinates on the completion. -/
open MeasureTheory Filter Finset Real
open scoped Topology ComplexConjugate
noncomputable section
namespace Kawasaki

theorem fourier_integrable (f : C(Torus,ℂ)) (k : Frequency) :
    Integrable (fun v => f v * conj (charT k v)) haarTorus :=
  (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem fourierT_sub (f g : C(Torus,ℂ)) (k : Frequency) :
    fourierT (f-g) k = fourierT f k - fourierT g k := by
  simp only [fourierT, ContinuousMap.sub_apply, sub_mul]
  exact integral_sub (fourier_integrable _ _) (fourier_integrable _ _)

theorem fourierT_smul (c : ℂ) (f : C(Torus,ℂ)) (k : Frequency) :
    fourierT (c • f) k = c * fourierT f k := by
  simp only [fourierT, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem fourierT_cont (k : Frequency) : Continuous (fun f => fourierT f k) := by
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_norm_sub_le]
  intros f g
  simpa only [fourierT_sub, NNReal.coe_one, one_mul] using fourierT_le (f-g) k

variable {ρ : Plane → ℝ} (h : Cutoff ρ) (s : ℝ)

theorem piece_cont (j : ℕ) : Continuous (piece h s j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : Little h s × Torus => (p.1 : BlockSpace) (j,p.2)
  exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_const.prodMk continuous_snd))

def coeff (v : Little h s) : Spectrum := fun k =>
  ∑ j ∈ range (modeLevel k + 1),
    (dyadicWeight (-s) j : ℂ) * fourierT (piece h s j v) k

theorem coeff_cont (k : Frequency) : Continuous (fun v => coeff h s v k) := by
  exact continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((fourierT_cont k).comp (piece_cont h s j))

theorem coeff_finite {S : Finset Frequency} {u : Spectrum} (hu : covers S u) :
    coeff h s (encode h s S u) = u := by
  funext k
  refine Eq.trans ?_ (h.coeff_recover u (modeLevel k) (modeLevel_covers k))
  refine sum_congr rfl fun j _ => ?_
  rw [piece_finite h s hu, fourierT_smul, ← mul_assoc, ← Complex.ofReal_mul,
    weight_neg, inv_mul_cancel₀ (weight_pos s j).ne', Complex.ofReal_one, one_mul]

theorem encode_cont (S : Finset Frequency) : Continuous (encode h s S) := by
  unfold encode
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

theorem encoded_span (v : BlockSpace) (hv : v ∈ polySpan h s) :
    ∃ (S : Finset Frequency) (u : Spectrum), covers S u ∧ (encode h s S u : BlockSpace) = v := by
  obtain ⟨c, he⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  refine ⟨c.support, c, fun k hk => Finsupp.notMem_support_iff.mp hk, ?_⟩
  simp only [encode, Submodule.coe_sum, Submodule.coe_smul_of_tower, monomial]
  exact he

theorem dense_poly (v : Little h s) :
    ∃ (S : ℕ → Finset Frequency) (u : ℕ → Spectrum), (∀ n, covers (S n) (u n)) ∧
      Tendsto (fun n => encode h s (S n) (u n)) atTop (𝓝 v) := by
  have hv : (v : BlockSpace) ∈ closure (polySpan h s : Set BlockSpace) := v.property
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hv
  choose S u hcov he using fun n => encoded_span h s (a n) (ha n)
  refine ⟨S,u,hcov,tendsto_subtype_rng.mpr ?_⟩
  exact ht.congr' (Eventually.of_forall fun n => (he n).symm)

end Kawasaki
