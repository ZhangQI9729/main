import Kawasaki.FixedMass

/-! Simultaneous constraints on the full half-line. -/
open MeasureTheory Filter TopologicalSpace
open scoped Topology ComplexConjugate
noncomputable section
namespace Kawasaki
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ReversibleLaw.always {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {Y : ℝ → Ω → E} (h : ReversibleLaw P Y)
    (hc : ∀ w, ContinuousOn (fun t => Y t w) (Set.Ici 0))
    {f : E → ℂ} {c : ℂ} (hf : Continuous f) (he : ∀ᵐ x ∂P.map (Y 0), f x = c) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → f (Y t w) = c := by
  let d := denseSeq (Set.Ici (0 : ℝ))
  have hi (i : ℕ) : ∀ᵐ w ∂P, f (Y (d i) w) = c := by
    apply ae_of_ae_map (h.meas _ (d i).property).aemeasurable (p := fun x => f x = c)
    rw [h.marginal _ (d i).property]
    exact he
  filter_upwards [ae_all_iff.mpr hi] with w hw t ht
  have hd : (fun r : Set.Ici (0:ℝ) => f (Y r w)) = fun _ => c :=
    (denseRange_denseSeq _).equalizer (hf.comp (continuousOn_iff_continuous_restrict.mp (hc w)))
      continuous_const (funext hw)
  exact congrFun hd ⟨t,ht⟩

variable {ρ : Plane → ℝ} {h : Cutoff ρ} {s d b : ℝ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {β : ℕ → ℝ} {m : ℕ → ℤ} {Y : ℝ → Ω → Little h s} [IsProbabilityMeasure P]

theorem GridLimit.simultaneous (hl : GridLimit h size K β m d b s (P.map (Y 0)))
    (hy : ReversibleLaw P Y) (hc : ∀ w, ContinuousOn (fun t => Y t w) (Set.Ici 0))
    {M : ℝ} (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M)) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → coeff h s (Y t w) 0 = (M:ℂ) ∧ RealSpectrum (coeff h s (Y t w)) := by
  have hr (k : Frequency) : ∀ᵐ w ∂P, ∀ t, 0 ≤ t →
      coeff h s (Y t w) (-k) - conj (coeff h s (Y t w) k) = 0 :=
    hy.always hc ((coeff_cont _ _ _).sub (Complex.continuous_conj.comp (coeff_cont _ _ _)))
      (hl.real.mono fun _ hx => sub_eq_zero.mpr (hx k))
  filter_upwards [ae_all_iff.mpr hr,hy.always hc (coeff_cont _ _ 0) (hl.mass hm)] with w hw he t ht
  exact ⟨he t ht,fun k => sub_eq_zero.mp (hw k t ht)⟩

end Kawasaki

