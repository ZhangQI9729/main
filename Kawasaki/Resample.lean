import Kawasaki.ShiftInvariant

/-! Shift invariance implies invariance under independent resampling.
A probability law fixed by resampling every individual coordinate must
be the product law. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}
variable {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ]

def replaceAt (i : J) (z : (J → ℝ) × ℝ) := shift i (-z.1 i + 1*z.2) z.1

theorem replace_meas (i : J) : Measurable (replaceAt i) :=
  (shift_joint i).comp (show Measurable
    (fun z : (J → ℝ) × ℝ => (z.1,-z.1 i + 1*z.2)) by fun_prop)

theorem replace_val (i : J) (z : (J → ℝ) × ℝ) : replaceAt i z i = z.2 := by
  simp [replaceAt]

theorem replace_other {j : J} (h : j ≠ i) (z : (J → ℝ) × ℝ) :
    replaceAt i z j = z.1 j := shift_other h _ _

theorem replace_ae (hu : 0 < u i) (hf : Measurable F)
    (he : ∀ t, ∀ᵐ x ∂product u, F (shift i t x) = F x) :
    ∀ᵐ z ∂(product u).prod (law (u i)), F (replaceAt i z) = F z.1 := by
  have hh : ∀ᵐ x ∂product u, ∀ᵐ t ∂law (u i), F (shift i t x) = F x := by
    refine (Measure.ae_ae_comm ?_).mpr (ae_of_all _ he)
    exact measurableSet_eq_fun (hf.comp (shift_joint i)) (hf.comp measurable_fst)
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact measurableSet_eq_fun (hf.comp (replace_meas i)) (hf.comp measurable_fst)
  filter_upwards [hh] with x hx
  have ha := affine_ac hu (-x i) (b := 1) one_ne_zero
  exact ae_of_ae_map (by fun_prop : AEMeasurable (fun y : ℝ => -x i + 1*y) (law (u i)))
    (ha.ae_le hx)

theorem replace_box {S : Finset J} {B : J → Set ℝ} (i : J) :
    replaceAt i ⁻¹' Set.pi (↑S) B =
      (Set.pi (↑(S.erase i)) B) ×ˢ (if i ∈ S then B i else univ) := by
  ext z
  simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,Finset.mem_erase]
  constructor
  · intro h
    refine ⟨fun j hj => (replace_other hj.1 z) ▸ h j hj.2,?_⟩
    split
    · rename_i hi; rw [← replace_val i z]; exact h i hi
    exact mem_univ _
  rintro ⟨hx,hy⟩ j hj
  by_cases he : j = i
  · subst j; rw [replace_val]; rwa [if_pos hj] at hy
  rw [replace_other he]
  exact hx j ⟨he,hj⟩

theorem replace_product (u : J → ℝ) (i : J) :
    ((product u).prod (law (u i))).map (replaceAt i) = product u := by
  apply Measure.eq_infinitePi
  intro S B hB
  rw [Measure.map_apply (replace_meas _) (MeasurableSet.pi S.countable_toSet (fun j _ => hB j)),
    replace_box,Measure.prod_prod,product,Measure.infinitePi_pi _ (fun j _ => hB j)]
  split
  · rename_i hi
    exact Finset.prod_erase_mul _ _ hi
  rename_i hi
  rw [Finset.erase_eq_of_notMem hi,measure_univ,mul_one]

theorem resample_unique (h : ∀ i, (μ.prod (law (u i))).map (replaceAt i) = μ) :
    μ = product u := by
  apply Measure.eq_infinitePi
  intro S B hB
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hm := MeasurableSet.pi (insert i S).countable_toSet (fun j _ => hB j)
    have he := Measure.map_apply (μ := μ.prod (law (u i))) (replace_meas i) hm
    rw [h i,replace_box,Finset.erase_insert hi,if_pos (Finset.mem_insert_self _ _),
      Measure.prod_prod,ih] at he
    rw [he,Finset.prod_insert hi,mul_comm]

end Kawasaki.Reversal
