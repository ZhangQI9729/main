import Kawasaki.TimeGridLocal

/-! Agreement on a countable dense set of every overlap gives a single measurable modification on the full real line. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Window T → Ω → E}
  {hT : 0 < T} {A B : ℝ}
open TopologicalSpace
variable {U : ℝ → Ω → ℝ} {V : ℕ → ℝ → Ω → ℝ}

theorem overlaps (hc : ∀ n w, Continuous fun t => V n t w)
    (he : ∀ n, ∀ t ∈ centered n, V n t =ᵐ[P] U t) (n m : ℕ) :
    ∀ᵐ w ∂P, ∀ t ∈ centered n ∩ centered m, V n t w = V m t w := by
  let S := centered n ∩ centered m
  haveI : Nonempty S := ⟨⟨0,centered_zero n,centered_zero m⟩⟩
  let z := denseSeq S
  have hh (i) : V n (z i) =ᵐ[P] V m (z i) :=
    (he n _ (z i).property.1).trans (he m _ (z i).property.2).symm
  filter_upwards [ae_all_iff.mpr hh] with w hw t ht
  have h : (fun x : S => V n x.val w) = fun x : S => V m x.val w :=
    (denseRange_denseSeq S).equalizer ((hc n w).comp continuous_subtype_val)
      ((hc m w).comp continuous_subtype_val) (funext hw)
  exact congrFun h ⟨t,ht⟩

theorem global [IsProbabilityMeasure P] (hp : 3 ≤ p) (hB : 0 ≤ B)
    (hm : ∀ t, Measurable (U t)) (hi : ∀ t, AllLp P (U t))
    (he : ∀ r t, r ≤ t → (∫ w, ‖U t w-U r w‖^(2*p) ∂P) ≤ B*(t-r)^p) :
    ∃ Y : ℝ → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ w, Continuous fun t => Y t w) ∧
      ∀ t, Y t =ᵐ[P] U t := by
  classical
  choose V hv hc hh using translated hp hB hm hi he
  choose n hn using covers
  have ha := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => overlaps hc hh i j
  obtain ⟨N,hN,hmN,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  let Y t w := if w ∈ N then (0:ℝ) else V (n t) t w
  refine ⟨Y,fun t => Measurable.ite hmN measurable_const (hv _ _),?_,?_⟩
  · intro w
    by_cases hw : w ∈ N
    · simp only [Y,if_pos hw]; exact continuous_const
    have he' := of_not_not (fun h => hw (hN h))
    apply continuous_iff_continuousAt.mpr
    intro t
    refine (hc (n t) w).continuousAt.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds (hn t)] with v hv
    exact (he' (n t) (n v) v ⟨hv,hn v⟩).trans (if_neg hw).symm
  · intro t
    filter_upwards [hh (n t) t (hn t),show ∀ᵐ w ∂P, w ∉ N by simpa [ae_iff]] with w he' hw
    simpa only [Y,if_neg hw] using he'

end Kawasaki.TimeGrid

