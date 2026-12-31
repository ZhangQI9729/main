import Kawasaki.BrownianIndependence

/-! Brownian motion in the specified filtration, on the whole positive
time axis. Independence is formulated on the product sigma algebra of
all path evaluations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}

structure IsBrownian (P : Measure W) (𝓕 : Filtration ℝ m) (M : ℝ → W → ℝ) : Prop where
  zero : M 0 = 0
  adapted : ∀ t, 0 ≤ t → Measurable[𝓕 t] (M t)
  cont : ∀ᵐ w ∂P, ContinuousOn (fun t => M t w) (Ici 0)
  increments : ∀ s t, 0 ≤ s → s ≤ t →
    ConditionalLaw P (𝓕 s) (inc M s t) (gaussianReal 0 (t-s).toNNReal)

def GlobalDiagonal (P : Measure W) (𝓕 : Filtration ℝ m)
    (B : ι → ℝ → W → ℝ) (v : ι → ℝ) : Prop :=
  ∀ T, 0 ≤ T → DiagonalBracket P 𝓕 T B v

namespace GlobalDiagonal
variable (h : GlobalDiagonal P 𝓕 B v)
include h

omit [IsProbabilityMeasure P] in
theorem measurable (i : ι) (t : ℝ≥0) : Measurable (B i t.val) :=
  (h t t.property).read_meas i ⟨t,t.property,le_rfl⟩

omit [IsProbabilityMeasure P] in
theorem continuous (i : ι) : ∀ᵐ w ∂P, ContinuousOn (fun t => B i t w) (Ici 0) := by
  have hc (n : ℕ) := ((h n (Nat.cast_nonneg n)).diag i).left.cont
  filter_upwards [ae_all_iff.mpr hc] with w hw t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact (hw n t ⟨ht,hn.le⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Iic_mem_nhds hn))

theorem brownian (i : ι) (hv : v i = 1) : IsBrownian P 𝓕 (B i) where
  zero := ((h 0 le_rfl).diag i).left.zero
  adapted t ht := ((h t ht).diag i).left.mart.adapted ⟨ht,le_rfl⟩ le_rfl
  cont := h.continuous i
  increments s t hs hst := by
    simpa only [hv,mul_one] using ((h t (hs.trans hst)).diag i).gaussian hs hst le_rfl

theorem independent :
    iIndepFun (fun i w (t : ℝ≥0) => B i t.val w) P := by
  apply iIndepFun.iIndepFun_process (X := fun i (t : ℝ≥0) => B i t.val) h.measurable
  intro I J
  obtain ⟨T,hT⟩ := (Finset.univ.biUnion J).exists_le
  let r (i : I) (t : J i) : Window T := ⟨t.val,t.val.property,
    hT _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,t.property⟩)⟩
  have hi := ((h T T.property).reindex (f := (Subtype.val : ↥I → ι))
    Subtype.val_injective).independent
  exact hi.comp (fun i x t => x (r i t)) (fun i => measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem independent_initial {E : Type} [MeasurableSpace E] {Z : W → E}
    (hz : Measurable[𝓕 0] Z) :
    IndepFun Z (fun w i (t : ℝ≥0) => B i t.val w) P := by
  have he : IndepFun Z (fun w (t : ℝ≥0) i => B i t.val w) P := by
    apply IndepFun.indepFun_process (Y := fun (t : ℝ≥0) w i => B i t.val w)
      (hz.mono (𝓕.le _) le_rfl).aemeasurable (fun t => measurable_pi_lambda _ fun i => h.measurable i t)
    intro S
    obtain ⟨T,hT⟩ := S.exists_le
    let r (t : S) : Window T := ⟨t.val,t.val.property,hT _ t.property⟩
    exact ((h T T.property).independent_initial hz).comp measurable_id
      (show Measurable (fun x : ι → Window T → ℝ => fun (t : S) i => x i (r t)) by fun_prop)
  exact he.comp measurable_id (show Measurable
    (fun x : ℝ≥0 → ι → ℝ => fun i t => x t i) by fun_prop)

end GlobalDiagonal
end Kawasaki
