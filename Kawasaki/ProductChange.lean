import Kawasaki.WaveTransport

/-! Finite modifications of countable products. Only the coordinates
which change need a Radon–Nikodym derivative. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r : J → ℝ} {X : Ω → J → ℝ} {g : J → Ω → ℝ} {A : Finset J}

variable {μ ν : J → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {f : J → ℝ → ℝ≥0∞}

theorem finite_change (hf : ∀ i, Measurable (f i))
    (hd : ∀ i, (μ i).withDensity (f i) = ν i) (ha : ∀ i ∉ A, ∀ x, f i x = 1) :
    Measure.infinitePi ν =
      (Measure.infinitePi μ).withDensity (fun x => ∏ i ∈ A, f i (x i)) := by
  classical
  apply pi_law_ext
  intro S
  apply subprojection (S := A ∪ S) _ Finset.subset_union_right
  have he : (fun x : J → ℝ => ∏ i ∈ A, f i (x i)) = fun x => ∏ i ∈ A ∪ S, f i (x i) :=
    funext fun x => Finset.prod_subset Finset.subset_union_left fun i _ hi => ha i hi _
  rw [he,projection_density hf hd]

theorem finite_change_ac (h : ∀ i, ν i ≪ μ i) (he : ∀ i ∉ A, ν i = μ i) :
    Measure.infinitePi ν ≪ Measure.infinitePi μ := by
  classical
  let f (i : J) := if i ∈ A then (ν i).rnDeriv (μ i) else fun _ => 1
  have hf (i : J) : Measurable (f i) := by
    unfold f; split
    · exact Measure.measurable_rnDeriv _ _
    · exact measurable_const
  have hd (i : J) : (μ i).withDensity (f i) = ν i := by
    unfold f; split
    · exact Measure.withDensity_rnDeriv_eq _ _ (h i)
    · rename_i hi
      simp [he i hi]
  rw [finite_change hf hd (A := A) (fun i hi _ => by simp [f,hi])]
  exact withDensity_absolutelyContinuous _ _

theorem affine_ac {v : ℝ} (hv : 0 < v) (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (law v).map (fun x => a + b*x) ≪ law v := by
  have he : (fun x => a + b*x) = (fun x => a+x) ∘ (fun x => b*x) := rfl
  have ht := (Real.toNNReal_pos.mpr hv).ne'
  rw [he,← Measure.map_map (by fun_prop) (by fun_prop),law,gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  apply Measure.AbsolutelyContinuous.trans _ (gaussianReal_absolutelyContinuous' _ ht)
  apply gaussianReal_absolutelyContinuous
  exact mul_ne_zero (fun e => pow_ne_zero 2 hb (congrArg (fun x : NNReal => (x:ℝ)) e)) ht

theorem rotate_ac (hu : ∀ i, 0 < u i) (hx : Measurable X)
    (hp : ∀ i, sin (r i) ≠ 0) (he : ∀ i ∉ A, r i = π/2) :
    (P.prod (product u)).map (rotate X r 1) ≪ product u := by
  have h₁ (x : Ω) : (product u).map (fun y => rotate X r 1 (x,y)) ≪ product u := by
    let a (i : J) (y : ℝ) := cos (r i)*X x i + sin (r i)*y
    have hm (i) : Measurable (a i) := by unfold a; fun_prop
    haveI : ∀ i, IsProbabilityMeasure ((law (u i)).map (a i)) := fun i =>
      Measure.isProbabilityMeasure_map (μ := law (u i)) (hm i).aemeasurable
    have hq : (fun y => rotate X r 1 (x,y)) = fun y i => a i (y i) := by
      ext; simp [a,rotate]
    rw [hq,product,Measure.infinitePi_map_pi _ hm]
    apply finite_change_ac (A := A) (fun i => affine_ac (hu i) _ (hp i))
    intro i hi
    simp [he i hi]
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h₀
  rw [Measure.map_apply (rotate_meas hx _ _) hs,Measure.prod_apply
    ((rotate_meas hx _ _) hs)]
  have h₂ (x : Ω) : product u ((fun y => rotate X r 1 (x,y)) ⁻¹' s) = 0 := by
    have hq : Measurable (fun y => rotate X r 1 (x,y)) :=
      (rotate_meas hx r 1).comp measurable_prodMk_left
    rw [← Measure.map_apply hq hs]
    exact h₁ x h₀
  exact (lintegral_congr_ae (g := fun _ => 0) (ae_of_all _ h₂)).trans (by simp)

end Kawasaki.Reversal
