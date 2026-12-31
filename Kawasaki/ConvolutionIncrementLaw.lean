import Kawasaki.ConvolutionRectangles

/-! Joint distribution of all increments in a finite rectangular array. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : RealMode → ℝ → Ω → ℝ}
  {W : Type} [m : MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ m} {G : RealMode → ℝ → W → ℝ}
  {ι : Type} [Fintype ι] {f : ι → RealMode} {n : ℕ} {t₀ : Fin (n+1) ↪o ℝ}
variable (hg : DiagonalBracket Q 𝓕 T G (fun _ => 1))
  (hf : Function.Injective f) (ht : ∀ j, t₀ j ∈ Icc 0 T)
include hg hf ht

theorem increments_map :
    Q.map (fun w (k : ι × Fin n) =>
      G (f k.1) (t₀ k.2.succ) w-G (f k.1) (t₀ k.2.castSucc) w) =
    normalProduct (fun k => t₀ k.2.succ - t₀ k.2.castSucc) := by
  have hm (i j) : Measurable (G (f i) (t₀ j)) := hg.read_meas (f i) ⟨_,ht j⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have hu : Measurable (fun w (k : ι × Fin n) =>
      G (f k.1) (t₀ k.2.succ) w-G (f k.1) (t₀ k.2.castSucc) w) :=
    measurable_pi_lambda _ fun k => (hm k.1 _).sub (hm k.1 _)
  have hv : MeasurableSet (univ.pi s) := MeasurableSet.pi countable_univ fun k _ => hs k
  rw [Measure.map_apply hu hv,Fintype.prod_prod_type,Finset.prod_comm]
  refine Eq.trans (congrArg Q ?_) (increments_event hg hf ht s hs Finset.univ)
  ext w
  simp [jointInc,inc,Prod.forall]
  exact forall_comm

theorem partition_of_bracket {j : Fin (n+1)} (hj : t₀ j = 0) :
    (Q.map (observations G f t₀)).map (differences j) =
    (normalProduct (fun k : ι × Fin n => t₀ k.2.succ - t₀ k.2.castSucc)).map
      (fun z => ((0 : ι → ℝ),z)) := by
  have hm : Measurable (observations G f t₀) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k => hg.read_meas (f i) ⟨_,ht k⟩
  have hi : Measurable (fun w (k : ι × Fin n) =>
      G (f k.1) (t₀ k.2.succ) w-G (f k.1) (t₀ k.2.castSucc) w) :=
    measurable_pi_lambda _ fun k => (hg.read_meas _ ⟨_,ht k.2.succ⟩).sub
      (hg.read_meas _ ⟨_,ht k.2.castSucc⟩)
  rw [Measure.map_map (differences_embedding j).measurable hm,
    ← increments_map hg hf ht,Measure.map_map (by fun_prop) hi]
  congr 1
  funext w
  simp [differences,observations,hj,fun i => (hg.diag i).left.zero]
  rfl

end Kawasaki.Convolution

