import Kawasaki.ConvolutionIncrementLaw

/-! The forward array of a two-sided Brownian motion has the law of the normalized bracket. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : RealMode → ℝ → Ω → ℝ}
  {W : Type} [m : MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ m} {G : RealMode → ℝ → W → ℝ}
open Energy RealMode

def array (T : ℝ) (B : RealMode → ℝ → Ω → ℝ) (w : Ω) (k : RealMode × Window T) :=
  B k.1 k.2 w

omit [IsProbabilityMeasure P] in
theorem TwoSided.array_meas (hb : TwoSided P B) (T : ℝ) : Measurable (array T B) :=
  measurable_pi_lambda _ fun _ => hb.measurable _ _

omit [IsProbabilityMeasure Q] in
theorem bracket_array_meas {v : RealMode → ℝ} (hg : DiagonalBracket Q 𝓕 T G v) :
    Measurable (array T G) := measurable_pi_lambda _ fun k => hg.read_meas k.1 k.2

theorem TwoSided.array_law (hb : TwoSided P B) (ht : 0 ≤ T)
    (hg : DiagonalBracket Q 𝓕 T G (fun _ => 1)) :
    P.map (array T B) = Q.map (array T G) := by
  classical
  apply pi_law_ext
  intro S
  let D := S.image Prod.fst
  let A : Finset ℝ := insert 0 (S.image fun k => k.2.val)
  have h0 : (0:ℝ) ∈ A := Finset.mem_insert_self _ _
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.mpr (show A.Nonempty from ⟨_,h0⟩))
  let t := A.orderEmbOfFin hn
  have ht' (j) : t j ∈ Icc 0 T := by
    have hj : t j ∈ A := A.orderEmbOfFin_mem hn j
    rcases Finset.mem_insert.mp hj with hj|hj
    · rw [hj]; exact left_mem_Icc.mpr ht
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hj
    rw [← hk]
    exact k.2.property
  have hr (r) (hr' : r ∈ A) : ∃ k, t k = r := by
    rw [← A.image_orderEmbOfFin_univ hn] at hr'
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hr'
    exact ⟨_,hk⟩
  obtain ⟨j,hj⟩ := hr 0 h0
  choose k hk using fun l : S => hr l.val.2.val
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun k => k.2.val) l.property))
  let f : D → RealMode := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have he : P.map (observations B f t) = Q.map (observations G f t) :=
    (differences_embedding j).map_injective ((hb.partition hf t hj).trans
      (partition_of_bracket hg hf ht' hj).symm)
  let g (y : D → Fin (n+1) → ℝ) (l : S) :=
    y ⟨l.val.1,Finset.mem_image_of_mem _ l.property⟩ (k l)
  have hm : Measurable g := by unfold g; fun_prop
  have hm' : Measurable (observations G f t) := measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun j => hg.read_meas (f i) ⟨_,ht' j⟩
  have hh := congrArg (Measure.map g) he
  rw [Measure.map_map hm (hb.observations_meas _ _),Measure.map_map hm hm'] at hh
  rw [Measure.map_map S.measurable_restrict (hb.array_meas T),
    Measure.map_map S.measurable_restrict (bracket_array_meas hg)]
  simpa only [Function.comp_def,array,Finset.restrict,g,observations,f,hk] using hh

end Kawasaki.Convolution

