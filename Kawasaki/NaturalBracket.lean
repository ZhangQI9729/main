import Kawasaki.GlobalMartingale

/-! Reducing an arbitrary supporting filtration to the natural one,
including the null-set changes required for the drift process. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
    {a d ν A χ M D T t : ℝ} {r : ℕ}
    {G G' : W × ℝ → Little H (-(1/8))}

section
variable {𝓕 𝓖 : Filtration ℝ m} {L N : ℝ → W → ℝ} {c : ℝ}
    (hl : ∀ t, 0 ≤ t → 𝓖 t ≤ 𝓕 t) (ht : 0 ≤ T)

include hl ht in
theorem OnWindow.smaller (h : OnWindow P 𝓕 T L) (hz : L 0 = 0)
    (hm : ∀ t ∈ Icc 0 T, Measurable[𝓖 t] (L t)) : OnWindow P 𝓖 T L :=
  martingale_window ht hz hm (fun _ hu => h.integrable hu)
    fun s _ hs hst hu _ he => h.eq hs hst hu (hl s hs _ he)

include hl ht in
theorem SquareMartingale.smaller (h : SquareMartingale P 𝓕 T L)
    (hm : ∀ t ∈ Icc 0 T, Measurable[𝓖 t] (L t)) : SquareMartingale P 𝓖 T L :=
  ⟨h.zero,h.cont,h.mart.smaller hl ht h.zero hm,h.square⟩

include hl ht in
theorem LinearBracket.smaller (h : LinearBracket P 𝓕 T L N c)
    (hm : ∀ t ∈ Icc 0 T, Measurable[𝓖 t] (L t))
    (hn : ∀ t ∈ Icc 0 T, Measurable[𝓖 t] (N t)) : LinearBracket P 𝓖 T L N c :=
  ⟨h.left.smaller hl ht hm,h.right.smaller hl ht hn,
    h.product.smaller hl ht (by ext; simp [corrected,h.left.zero])
      (fun t hu => ((hm t hu).mul (hn t hu)).sub measurable_const)⟩

end

theorem fieldMP_zero (Y : FieldVersions H W) (V : WickMap H) (ν A χ : ℝ) (p : Probe) :
    fieldMP Y V ν A χ p 0 = 0 := by
  ext; simp [fieldMP,Probe.mp,fluctuation,Probe.drift]

theorem fieldMP_adapted (Y : FieldVersions H W) (hV : χ ≠ 0 → Measurable V)
    (ν A : ℝ) (p : Probe) (ht : 0 ≤ t) :
    Measurable[Y.history t] (fieldMP Y V ν A χ p t) := by
  have ha := Y.adapted zero_lt_one
  have hv := (p.view_cont H (-1)).measurable
  let f (x : Little H (-1)) := driftFunctional H (-1) (-(1/8)) ν A χ p.support p.z x (V x)
  have hm : Measurable f := by
    by_cases hc : χ = 0
    · simp only [f,driftFunctional,driftTest,hc,zero_mul,add_zero]
      exact (polyPair_cont _ _).measurable.comp (coeff_embedding H _).measurable
    exact ((polyPair_cont _ _).measurable.comp (coeff_embedding H _).measurable).add
      (measurable_const.mul ((polyPair_cont _ _).measurable.comp
        ((coeff_embedding H _).measurable.comp (hV hc))))
  have hi : Measurable[Y.history t] (integrated (Y.state zero_lt_one) f t) :=
    integrated_adapted (Y := Y.state zero_lt_one) (fun _ => Y.measurable zero_lt_one _)
      (fun w => (Y.state_cont zero_lt_one w).continuousOn) hm ht
  exact ((hv.comp (ha t).measurable).sub
    (hv.comp ((ha 0).measurable.mono (Y.history.mono ht) le_rfl))).sub hi

theorem FieldVersions.history_sub {𝓕 : Filtration ℝ m}
    (ha : ∀ t, 0 ≤ t → Measurable[𝓕 t] (Y.field zero_lt_one t)) :
    ∀ t, 0 ≤ t → Y.history t ≤ 𝓕 t := by
  intro t ht
  exact iSup₂_le fun r hr => measurable_iff_comap_le.mp
    ((ha (max 0 r) (le_max_left _ _)).mono (𝓕.mono (max_le ht hr)) le_rfl)

end Kawasaki
