import Kawasaki.PairLimit

/-! The same field paths carry the two laws on one space. A single
modification under the reference law also works under the tilted law. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ η : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {D ν A χ : ℝ} {φ : ℕ → ℕ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : FieldVersions H W}

theorem WeakLimit.modify {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {Z : ∀ n, Ω n → E} {U : W → E} (hl : WeakLimit μ Z P U)
    {f : W → W} (hf : Measurable f) (he : f =ᵐ[P] id) : WeakLimit μ Z P (U ∘ f) :=
  hl.mapping id hl.meas (hl.limit.comp hf) (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl)
    (he.mono fun _ hw => congrArg U hw) (ae_of_all _ fun _ => continuousAt_id)

namespace Equilibrium

def ObservedLimit (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (η : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (η n)]
    (d : ℝ) (φ : ℕ → ℕ) {W : Type} [MeasurableSpace W] (P : Measure W)
    [IsProbabilityMeasure P] (Y : FieldVersions H W) :=
  ∀ (s : ℝ) (hs : 0 < s) (T : ℝ), 0 ≤ T →
    WeakLimit (Ω := fun n => Ω (φ n)) (fun n => η (φ n))
      (fun n => (hx (φ n)).fieldPath H d s T) P (Y.path hs T)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem observed_of_diagonal
    (hl : ∀ i, WeakLimit (Ω := fun n => Ω (φ n)) (fun n => η (φ n))
      (fun n => (hx (φ n)).fieldPath H d (loss i) (horizon i)) P (fun w => Y.diagonal w i)) :
    ObservedLimit hx η d φ P Y := by
  intro s hs T hT
  obtain ⟨i,hi,he⟩ := large_window hs T
  refine (hl i).mapping (DPath.cut (lipschitz_weaken H he) hi.le)
    (fun n => (hx (φ n)).chain.measurable_window hT _) (Y.path_meas hs hT) ?_
    (ae_of_all _ (Y.path_cut hs he hi.le))
    (ae_of_all _ fun w => DPath.cut_continuousAt _ _ (Y.cont w i))
  exact Eventually.of_forall fun n => ae_of_all _ fun w => DPath.ext fun t =>
    (weaken_field H he ((K (φ n)).gridX d b (X (φ n) t w))).symm

structure TwoLaws (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    [∀ n, IsProbabilityMeasure (μ n)] (η : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (η n)]
    (d : ℝ) (φ : ℕ → ℕ) {W : Type} [MeasurableSpace W] (P Q : Measure W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (Y : FieldVersions H W) : Prop where
  sub : StrictMono φ
  ac : P ≪ Q
  entropy : klDiv P Q ≤ liminf (fun n => klDiv (η (φ n)) (μ (φ n))) atTop
  tilted : ObservedLimit hx η d φ P Y
  reference : CommonLimit hx d φ Q Y

theorem two_laws (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (he : BoundedEntropy η μ) (ht : ∀ s T : ℝ, 0 < s → 0 ≤ T →
      CTight μ (fun n => (hx n).fieldPath H d s T)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : FieldVersions H W),
      TwoLaws hx η d φ P Q Y := by
  let Z (n : ℕ) (w : Ω n) : DiagonalPath H :=
    fun i => (hx n).fieldPath H d (loss i) (horizon i) w
  have hs (i n) : TopologicalSpace.IsSeparable (range fun w => Z n w i) :=
    (hx n).chain.separable_window (horizon i) _
  have ha' : ∀ z ∈ ⋃ n, range (Z n), FieldVersions.agreesAt H z := by
    intro z hz i j t u he
    obtain ⟨n,w,rfl⟩ := mem_iUnion.mp hz
    change coeff H _ (extendField H _ ((K n).gridX d b (X n t w))) =
      coeff H _ (extendField H _ ((K n).gridX d b (X n u w)))
    funext k
    rw [extendField_coeff,extendField_coeff,he]
  have ht' (i) : CTight μ (fun n w => Z n w i) := ht _ _ (loss_pos i) (horizon_pos i).le
  obtain ⟨φ,W,mW,P,Q,hP,hQ,Y,hφ,hac,hkl,hp,hq,hY⟩ := he.product Z
    (fun n i => (ht' i).meas n) hs (fun i => (ht' i).tight)
  have hc (i) : ∀ᵐ w ∂Q, Continuous (Y w i).val := (ht' i).limits hφ.tendsto_atTop (hq i)
  obtain ⟨f,hf,hf',hy⟩ := rectify (hY.and (ae_all_iff.mpr hc))
  let U : FieldVersions H W := ⟨Y ∘ f,fun i => (hq i).limit.comp hf,fun w => (hy w).2,
    fun w => FieldVersions.closure_agrees ha' (hy w).1 (hy w).2⟩
  refine ⟨φ,W,mW,P,Q,hP,hQ,U,hφ,hac,hkl,?_,?_⟩
  · exact observed_of_diagonal (fun i => (hp i).modify hf (hac.ae_le hf'))
  exact observed_of_diagonal (η := μ) (Y := U) (hx := hx) (fun i => (hq i).modify hf hf')

end Equilibrium
end Kawasaki
