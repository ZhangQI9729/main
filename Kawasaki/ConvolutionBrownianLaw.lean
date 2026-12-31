import Kawasaki.ConvolutionPartition

/-! Uniqueness of the full two-sided cylindrical Brownian law from the increment definition. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}
variable {B : RealMode → ℝ → Ω → ℝ} {ι : Type} [Fintype ι]
variable {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B' : RealMode → ℝ → Ω' → ℝ} {n : ℕ}

abbrev Label := RealMode × ℝ
def record (B : RealMode → ℝ → Ω → ℝ) (w : Ω) (k : Label) := B k.1 k.2 w

omit [IsProbabilityMeasure P] in
theorem TwoSided.record_meas (h : TwoSided P B) : Measurable (record B) :=
  measurable_pi_lambda _ fun k => h.measurable k.1 k.2

omit [IsProbabilityMeasure Q] in
theorem TwoSided.law (h : TwoSided P B) (h' : TwoSided Q B') :
    P.map (record B) = Q.map (record B') := by
  classical
  apply pi_law_ext
  intro S
  let D := S.image Prod.fst
  let A : Finset ℝ := insert 0 (S.image Prod.snd)
  have h0 : (0:ℝ) ∈ A := Finset.mem_insert_self _ _
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.mpr (show A.Nonempty from ⟨_,h0⟩))
  let t := A.orderEmbOfFin hn
  have hr (r) (hr' : r ∈ A) : ∃ k, t k = r := by
    rw [← A.image_orderEmbOfFin_univ hn] at hr'
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hr'
    exact ⟨_,hk⟩
  obtain ⟨j,hj⟩ := hr 0 h0
  choose k hk using fun l : S => hr l.val.2
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ l.property))
  let f : D → RealMode := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have he : P.map (observations B f t) = Q.map (observations B' f t) :=
    (differences_embedding j).map_injective ((h.partition hf t hj).trans (h'.partition hf t hj).symm)
  let g (y : D → Fin (n+1) → ℝ) (l : S) :=
    y ⟨l.val.1,Finset.mem_image_of_mem _ l.property⟩ (k l)
  have hm : Measurable g := by unfold g; fun_prop
  have hh := congrArg (Measure.map g) he
  rw [Measure.map_map hm (h.observations_meas _ _),Measure.map_map hm (h'.observations_meas _ _)] at hh
  rw [Measure.map_map S.measurable_restrict h.record_meas,Measure.map_map S.measurable_restrict h'.record_meas]
  simpa only [Function.comp_def,record,Finset.restrict,g,observations,f,hk] using hh

end Kawasaki.Convolution

