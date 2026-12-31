import Kawasaki.CriticalPathwise

/-! A Borel observation injective on a common full measure set
determines the law. The original sample spaces need no disintegration. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}

variable {X E : Type} [MeasurableSpace X] [MeasurableSpace E]

theorem recover_law [StandardBorelSpace X] [MeasurableSpace.CountablySeparated E]
    {P Q : Measure X} {S : Set X} {f : X → E} (hs : MeasurableSet S) (hf : Measurable f)
    (hi : InjOn f S) (hp : ∀ᵐ x ∂P, x ∈ S) (hq : ∀ᵐ x ∂Q, x ∈ S) (he : P.map f = Q.map f) :
    P = Q := by
  ext A hA
  let B := f '' (S ∩ A)
  have hb : MeasurableSet B :=
    (hs.inter hA).image_of_measurable_injOn hf (hi.mono inter_subset_left)
  have hu (R : Measure X) (hr : ∀ᵐ x ∂R, x ∈ S) : R.map f B = R A := by
    rw [Measure.map_apply hf hb]
    apply measure_congr
    filter_upwards [hr] with x hx
    apply propext
    change f x ∈ B ↔ x ∈ A
    constructor
    · rintro ⟨y,⟨hy,ha⟩,heq⟩
      rwa [← hi hy hx heq]
    exact fun ha => ⟨x,⟨hx,ha⟩,rfl⟩
  rw [← hu P hp,← hu Q hq,he]

theorem ae_set {τ : Measure ℝ} [IsFiniteMeasure τ] {p : X × ℝ → Prop}
    (hm : MeasurableSet {z | p z}) : MeasurableSet {x | ∀ᵐ t ∂τ, p (x,t)} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := τ) hm.compl)
    measurable_const

theorem lp_set [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E]
    {τ : Measure ℝ} [IsFiniteMeasure τ] {F : X × ℝ → E} (hm : Measurable F) :
    MeasurableSet {x | MemLp (fun t => F (x,t)) 8 τ} := by
  have he (x : X) : MemLp (fun t => F (x,t)) 8 τ ↔
      eLpNorm (fun t => F (x,t)) 8 τ < ∞ :=
    ⟨fun h => h.2,fun h => ⟨(hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,h⟩⟩
  simp only [he,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (8:ℝ≥0∞) ≠ 0)
    (by finiteness)]
  apply measurableSet_lt _ measurable_const
  exact ((hm.enorm.pow_const _).lintegral_prod_right').pow_const _

end Kawasaki.Comparison

