import Kawasaki.Peak

/-! Passage from finite grids to the continuous-time maximal inequality. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- A convenient real-valued Fatou estimate with a uniform expectation bound. -/
theorem limit_moment {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}
    (hm : ∀ n, Measurable (f n)) (hp : ∀ n w, 0 ≤ f n w) (hi : ∀ n, Integrable (f n) μ)
    (hu : ∀ n, (∫ w, f n w ∂μ) ≤ C) (hl : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Integrable g μ ∧ (∫ w, g w ∂μ) ≤ C := by
  have hc := (integral_nonneg (hp 0) (μ := μ)).trans (hu 0)
  have hg : 0 ≤ᶠ[ae μ] g := Eventually.of_forall fun w =>
    ge_of_tendsto' (hl w) (fun n => hp n w)
  have hb : ∫⁻ w, ENNReal.ofReal (g w) ∂μ ≤ ENNReal.ofReal C := by
    refine le_trans ?_ ((lintegral_liminf_le (μ := μ)
      (fun n => (hm n).ennreal_ofReal)).trans ?_)
    · apply lintegral_mono; intro w
      exact (ENNReal.tendsto_ofReal (hl w)).liminf_eq.symm.le
    · refine liminf_le_of_le (h := ?_)
      intro b h
      obtain ⟨n,hn⟩ := h.exists
      exact hn.trans ((ofReal_integral_eq_lintegral_ofReal (hi n)
        (Eventually.of_forall (hp n))).symm.le.trans (ENNReal.ofReal_le_ofReal (hu n)))
  have hi' : Integrable g μ :=
    ⟨(measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hl)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hg).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hg] at hb
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff hc).mp hb⟩

variable [IsFiniteMeasure μ] {𝓕 : Filtration ℝ m} {M : ℝ → Ω → ℝ} {a T p : ℝ}

theorem doob (h : Martingale M 𝓕 μ) (hr : RegularOn M a T) (ha : a ≤ T)
    (hp : 2 ≤ p) (hi : Integrable (fun w => |M T w| ^ p) μ) :
    Integrable (fun w => peak M a T w ^ p) μ ∧
    (∫ w, peak M a T w ^ p ∂μ) ≤ 4^p * ∫ w, |M T w| ^ p ∂μ := by
  obtain ⟨g,hg⟩ := (watch_countable a T).exists_eq_range (Set.insert_nonempty _ _)
  have hp' : 0 ≤ p := by linarith
  apply limit_moment (f := fun n : ℕ => levelPow M ((range n).image g) n p)
  · exact fun _ => levelPow_measurable
      (fun r _ => ((h.stronglyMeasurable r).mono (𝓕.le r)).measurable) _ _
  · exact fun n w => (levelPow_bounds _ _ (Nat.cast_nonneg n) hp' w).1
  · exact fun n => level_integrable h _ (Nat.cast_nonneg n) hp'
  · intro n
    apply doob_mesh h (Nat.cast_nonneg n) hp _ hi
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact (watch_sub ha (hg.symm ▸ Set.mem_range_self i)).2
  · exact fun w => (hr.approx ha hg w).rpow_const (.inr hp')

theorem doob_sq (h : Martingale M 𝓕 μ) (hr : RegularOn M a T) (ha : a ≤ T)
    (hi : MemLp (M T) 2 μ) :
    Integrable (fun w => peak M a T w ^ 2) μ ∧
    (∫ w, peak M a T w ^ 2 ∂μ) ≤ 16 * ∫ w, M T w ^ 2 ∂μ := by
  have hb : Integrable (fun w => |M T w| ^ (2:ℝ)) μ := by
    simpa only [Real.rpow_two,sq_abs] using hi.integrable_sq
  simpa only [Real.rpow_two,sq_abs,show (4:ℝ)^2 = 16 by norm_num] using doob h hr ha le_rfl hb

end Kawasaki
