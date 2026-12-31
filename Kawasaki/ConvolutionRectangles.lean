import Kawasaki.ConvolutionLinearReference

/-! Disjoint increments on every finite partition of a martingale window. -/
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

theorem increments_event (s : ι × Fin n → Set ℝ) (hs : ∀ k, MeasurableSet (s k))
    (S : Finset (Fin n)) :
    Q (⋂ j ∈ S, jointInc (G ∘ f) (t₀ j.castSucc) (t₀ j.succ) ⁻¹'
      univ.pi (fun i => s (i,j))) =
    ∏ j ∈ S, ∏ i, gaussianReal 0 (t₀ j.succ-t₀ j.castSucc).toNNReal (s (i,j)) := by
  have hu (j : Fin n) := t₀.monotone j.castSucc_lt_succ.le
  have hm (j : Fin n) : MeasurableSet (univ.pi (fun i => s (i,j))) :=
    MeasurableSet.pi countable_univ (fun i _ => hs _)
  induction S using Finset.induction_on_max with
  | h0 => simp
  | step k S hk ih =>
    have ha : MeasurableSet[𝓕 (t₀ k.castSucc)]
        (⋂ j ∈ S, jointInc (G ∘ f) (t₀ j.castSucc) (t₀ j.succ) ⁻¹'
          univ.pi (fun i => s (i,j))) := by
      refine MeasurableSet.biInter (Finset.countable_toSet S) fun j hj => ?_
      have hjk := t₀.monotone (Fin.succ_le_castSucc_iff.mpr (hk j hj))
      have hx (i) := ((hg.diag (f i)).left.mart.inc_meas (ht _).1 (hu j) (ht _).2).mono
        (𝓕.mono hjk) le_rfl
      letI : MeasurableSpace W := 𝓕 (t₀ k.castSucc)
      exact (measurable_pi_lambda _ hx) (hm j)
    have he := (hg.finite (ht _).1 (hu k) (ht _).2 hf).event ha (hm k)
    have hn : k ∉ S := fun e => (hk k e).false
    rw [Finset.set_biInter_insert,inter_comm,he,ih,Finset.prod_insert hn,mul_comm]
    simp only [normalProduct,Measure.pi_pi,mul_one]

end Kawasaki.Convolution

