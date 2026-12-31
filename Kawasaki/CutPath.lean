import Kawasaki.PathProducts

/-! Restriction of time and continuous inclusion of state spaces. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} (H : Cutoff ρ) {s t : ℝ}

def weaken (ht : t < s) (v : Little H s) : Little H t :=
  includeBall H ht ‖v‖ ⟨_,little_bound H _ v⟩

theorem coeff_weaken (ht : t < s) (v : Little H s) :
    coeff H t (weaken H ht v) = coeff H s v :=
  includeBall_coeff H ht ⟨_,little_bound H _ v⟩

theorem lipschitz_weaken (ht : t < s) : LipschitzWith 1 (weaken H ht) := by
  apply LipschitzWith.mk_one
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply little_of_bound H
  rw [coeff_sub,coeff_weaken,coeff_weaken,← coeff_sub]
  exact (little_bound H _ _).weaker ht.le

theorem weaken_field (ht : t < s) {N : ℕ} (f : Grid N → ℝ) :
    weaken H ht (extendField H s f) = extendField H t f := by
  apply coeff_injective H t
  rw [coeff_weaken]
  funext k
  rw [extendField_coeff,extendField_coeff]

namespace DPath
variable {T U : ℝ} {A B : Type} [MetricSpace A] [MetricSpace B]
    {g : A → B} (hg : LipschitzWith 1 g) (h : T ≤ U)

def restrictTime (t : Window T) : Window U := ⟨t,t.property.1,t.property.2.trans h⟩

theorem restrictTime_cont : Continuous (restrictTime h) :=
  continuous_subtype_val.subtype_mk _

def cut (hg : LipschitzWith 1 g) (h : T ≤ U) (f : DPath U A) : DPath T B where
  val := g ∘ f.val ∘ restrictTime h
  right t := by
    have he : MapsTo (restrictTime h) (Ici t) (Ici (restrictTime h t)) := fun _ hi => hi
    exact (hg.continuous.tendsto _).comp
      ((f.right _).comp (restrictTime_cont h).continuousWithinAt he)
  left t := by
    obtain ⟨x,hx⟩ := f.left (restrictTime h t)
    have he : MapsTo (restrictTime h) (Iio t) (Iio (restrictTime h t)) := fun _ hi => hi
    exact ⟨g x,(hg.continuous.tendsto x).comp
      (hx.comp ((restrictTime_cont h).continuousWithinAt.tendsto_nhdsWithin he))⟩
  bounded := (hg.isBounded_image f.bounded).subset <| by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,mem_range_self (restrictTime h t),rfl⟩

theorem cut_continuousAt {f : DPath U A} (hf : Continuous f.val) : ContinuousAt (cut hg h) f := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hd,he⟩ := j1_uniform hf (half_pos hε)
  refine ⟨δ,hd,fun k hk => lt_of_le_of_lt (dist_le_uniform (half_pos hε).le ?_) (half_lt_self hε)⟩
  intro t
  have ht := hg.dist_le_mul (k (restrictTime h t)) (f (restrictTime h t))
  simp only [NNReal.coe_one,one_mul] at ht
  exact ht.trans (he k hk _).le

end DPath
end Kawasaki
