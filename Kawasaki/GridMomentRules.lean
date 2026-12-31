import Kawasaki.SobolevCut

open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
variable {ι ι' : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {l' : Filter ι'} {P : ∀ i, Measure (Ω i)}
  {N : ι → ℕ} {f g : ∀ i, Ω i → Grid (N i) → ℝ} {x : ι → ℝ} {k : ι' → ι}
  {s t γ : ℝ} {ρ : Plane → ℝ}

theorem gn_mono {n : ℕ} (ρ : Plane → ℝ) (h : t ≤ s) (f : Grid n → ℝ) :
    gn ρ t f ≤ gn ρ s f := by
  apply gridNorm_le.mpr
  intro j hj
  apply le_trans _ (gridNorm_bound _ _ _ hj)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [weight_rpow,weight_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) h

theorem GridMom.weaken (h : GridMom l P ρ s f) (he : t ≤ s) : GridMom l P ρ t f := by
  apply Moments.mono h
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  exact (gn_mono ρ he _).trans (le_abs_self _)

theorem GridFade.weaken (h : GridFade l P ρ s f) (he : t ≤ s) : GridFade l P ρ t f := by
  apply Fading.mono h
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gn_pos _ _ _)]
  exact (gn_mono ρ he _).trans (le_abs_self _)

theorem Fading.of_square [∀ i, IsProbabilityMeasure (P i)] {F : ∀ i, Ω i → ℝ}
    (h : Fading l P (fun i w => F i w ^ 2)) : Fading l P F := by
  apply Fading.of_large
  intro p
  refine ⟨2*(p+1),by omega,fun ε hε => ?_⟩
  simp only [pow_mul]
  simpa only [_root_.abs_pow] using h (p+1) (by omega) ε hε

theorem Moments.of_square [∀ i, IsProbabilityMeasure (P i)] {F : ∀ i, Ω i → ℝ}
    (h : Moments l P (fun i w => F i w ^ 2)) : Moments l P F := by
  apply Moments.of_large
  intro p
  refine ⟨2*(p+1),by omega,?_⟩
  simp only [pow_mul]
  simpa only [_root_.abs_pow] using h (p+1) (by omega)

theorem GridFade.zero :
    GridFade l P ρ s (fun i _ => (0 : Grid (N i) → ℝ)) := by
  intro p hp ε hε
  have hz (i) : gn ρ s (0 : Grid (N i) → ℝ) = 0 := by
    refine le_antisymm (gridNorm_le.mpr fun j _ => ?_) (gn_pos _ _ _)
    have he : gridBlock ρ j (cx (0 : Grid (N i) → ℝ)) = 0 := by
      funext x; simp [gridBlock,gridOp_conv,convGrid,cx]
    rw [he,norm_zero,mul_zero]
  simp only [hz,abs_zero,zero_pow hp.ne']
  exact Eventually.of_forall fun _ => Upper.of_integral (integrable_zero _ _ _) (by simpa using hε.le)

theorem GridFade.sum {α : Type} (a : Finset α) {F : α → ∀ i, Ω i → Grid (N i) → ℝ}
    (h : ∀ j ∈ a, GridFade l P ρ s (F j)) :
    GridFade l P ρ s (fun i w => ∑ j ∈ a, F j i w) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert j a hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

theorem GridMom.sum {α : Type} (a : Finset α)
    {F : α → ∀ i, Ω i → Grid (N i) → ℝ} (h : ∀ j ∈ a, GridMom l P ρ s (F j)) :
    GridMom l P ρ s (fun i w => ∑ j ∈ a, F j i w) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp only [sum_empty]; exact GridFade.zero.bounded
  | @insert j a hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

end Kawasaki.Auxiliary
