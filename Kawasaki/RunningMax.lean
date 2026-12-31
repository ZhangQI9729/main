import Kawasaki.MaximalPower

/-! Finite running maxima and a bounded-weight estimate for the
absolute value of a real martingale. -/
open MeasureTheory Filter Finset
open scoped NNReal
noncomputable section
namespace Kawasaki
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℝ m}
  {M : ℝ → Ω → ℝ} {s t K p : ℝ} {D : Finset ℝ}

def maxMesh (M : ℝ → Ω → ℝ) (D : Finset ℝ) (w : Ω) : ℝ :=
  (D.sup fun r => ‖M r w‖₊ : ℝ≥0)

@[simp] theorem maxMesh_empty (M : ℝ → Ω → ℝ) (w : Ω) : maxMesh M ∅ w = 0 := by
  rw [maxMesh,sup_empty]; rfl

theorem maxMesh_insert (M : ℝ → Ω → ℝ) (s : ℝ) (D : Finset ℝ) (w : Ω) :
    maxMesh M (insert s D) w = max |M s w| (maxMesh M D w) := by
  rw [maxMesh,sup_insert,show _ ⊔ _ = max _ _ from rfl,NNReal.coe_max,
    coe_nnnorm,Real.norm_eq_abs]
  rfl

theorem maxMesh_nonneg (M : ℝ → Ω → ℝ) (D : Finset ℝ) (w : Ω) : 0 ≤ maxMesh M D w :=
  NNReal.coe_nonneg _

theorem maxMesh_mono {E : Finset ℝ} (h : D ⊆ E) (w : Ω) : maxMesh M D w ≤ maxMesh M E w :=
  NNReal.coe_le_coe.mpr (Finset.sup_mono h)

theorem maxMesh_le {w : Ω} {C : ℝ} (hC : 0 ≤ C) (h : ∀ r ∈ D, |M r w| ≤ C) :
    maxMesh M D w ≤ C := by
  change maxMesh M D w ≤ ((⟨C,hC⟩ : ℝ≥0):ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le; intro r hr
  exact NNReal.coe_le_coe.mp (show (‖M r w‖₊:ℝ) ≤ C by
    rw [coe_nnnorm,Real.norm_eq_abs]; exact h r hr)

theorem le_maxMesh (hs : s ∈ D) (w : Ω) : |M s w| ≤ maxMesh M D w := by
  rw [← Real.norm_eq_abs,← coe_nnnorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun r => ‖M r w‖₊) hs)

theorem maxMesh_measurable {m' : MeasurableSpace Ω}
    (h : ∀ r ∈ D, Measurable[m'] (M r)) : Measurable[m'] (maxMesh M D) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [show maxMesh M ∅ = fun _ => 0 from funext (maxMesh_empty _)]
    exact measurable_const
  | @insert r D _ ih =>
    rw [show maxMesh M (insert r D) = fun w => max |M r w| (maxMesh M D w) from
      funext (maxMesh_insert _ _ _)]
    exact (continuous_abs.measurable.comp (h _ (mem_insert_self _ _))).max (ih fun x hx => h x (mem_insert_of_mem hx))

def capped (M : ℝ → Ω → ℝ) (D : Finset ℝ) (K : ℝ) (w : Ω) := min K (maxMesh M D w)
def levelPow (M : ℝ → Ω → ℝ) (D : Finset ℝ) (K p : ℝ) (w : Ω) := capped M D K w ^ p

theorem levelPow_bounds (M : ℝ → Ω → ℝ) (D : Finset ℝ) (hK : 0 ≤ K) (hp : 0 ≤ p) (w : Ω) :
    0 ≤ levelPow M D K p w ∧ levelPow M D K p w ≤ K^p :=
  ⟨Real.rpow_nonneg (le_min hK (maxMesh_nonneg _ _ _)) _,
    Real.rpow_le_rpow (le_min hK (maxMesh_nonneg _ _ _)) (min_le_left _ _) hp⟩

theorem levelPow_mono (M : ℝ → Ω → ℝ) {E : Finset ℝ} (he : D ⊆ E)
    (hK : 0 ≤ K) (hp : 0 ≤ p) (w : Ω) :
    levelPow M D K p w ≤ levelPow M E K p w :=
  Real.rpow_le_rpow (le_min hK (maxMesh_nonneg _ _ _))
    (min_le_min le_rfl (maxMesh_mono he w)) hp

theorem levelPow_measurable {m' : MeasurableSpace Ω}
    (h : ∀ r ∈ D, Measurable[m'] (M r)) (K p : ℝ) : Measurable[m'] (levelPow M D K p) :=
  (measurable_const.min (maxMesh_measurable h)).pow_const _

theorem weighted_abs [IsFiniteMeasure μ] (h : Martingale M 𝓕 μ)
    (hst : s ≤ t) {U : Ω → ℝ} (hu : Measurable[𝓕 s] U) (hb : ∀ w, 0 ≤ U w ∧ U w ≤ K) :
    (∫ w, U w * |M s w| ∂μ) ≤ ∫ w, U w * |M t w| ∂μ := by
  have hm := (hu.mono (𝓕.le _) le_rfl).aestronglyMeasurable (μ := μ)
  have hi : Integrable (U*M t) μ := (h.integrable t).bdd_mul hm (c := K)
    (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb w).1]; exact (hb w).2)
  have he := condExp_mul_of_stronglyMeasurable_left hu.stronglyMeasurable hi (h.integrable t)
  have hr := integral_abs_condExp_le (m := 𝓕 s) (μ := μ) (U*M t)
  convert hr using 1
  · apply integral_congr_ae
    filter_upwards [he,h.condExp_ae_eq hst] with w huw hw
    simp only [huw,Pi.mul_apply,hw,abs_mul,abs_of_nonneg (hb w).1]
  · simp only [Pi.mul_apply,abs_mul,fun w => abs_of_nonneg (hb w).1]

end Kawasaki
