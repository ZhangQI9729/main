import Kawasaki.ConvergingTogether

/-! Joint convergence of observations approximated on one underlying
path space. The approximants share a cutoff parameter. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {W : Type} [MeasurableSpace W]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure W} [IsProbabilityMeasure P]
    {E D G : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
    [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    {X : ∀ n, Ω n → E} {Y : W → E} {A : ∀ n, Ω n → D} {B : W → D}
    {U : ∀ n, Ω n → G} {V : W → G}

theorem WeakLimit.continuous (h : WeakLimit μ X P Y) {f : E → D} (hf : Continuous f) :
    WeakLimit μ (fun n w => f (X n w)) P (fun w => f (Y w)) :=
  h.mapping f (fun n => hf.measurable.comp (h.meas n)) (hf.measurable.comp h.limit)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun _ => hf.continuousAt)

omit [MeasurableSpace D] [BorelSpace D] [MeasurableSpace G] [BorelSpace G] in
theorem bad_pair {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {δ ε : ℝ} {a b : W → D} {u v : W → G}
    (ha : P.real {w | δ < dist (a w) (b w)} ≤ ε/2)
    (hu : P.real {w | δ < dist (u w) (v w)} ≤ ε/2) :
    P.real {w | δ < dist (a w,u w) (b w,v w)} ≤ ε := by
  refine (real_event_bound ?_).trans ((add_le_add ha hu).trans_eq (add_halves ε))
  apply ae_of_all
  intro w
  simp only [mem_setOf_eq,Prod.dist_eq,lt_max_iff,imp_self]

namespace ApproxLaw

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace D] [BorelSpace G] in
theorem pair (ha : ApproxLaw μ X P Y A B) (hu : ApproxLaw μ X P Y U V) :
    ApproxLaw μ X P Y (fun n w => (A n w,U n w)) (fun w => (B w,V w)) := by
  obtain ⟨ma,mb,f,hf,ha,hb⟩ := ha
  obtain ⟨mu,mv,g,hg,hu,hv⟩ := hu
  refine ⟨fun n => (ma n).prodMk (mu n),mb.prodMk mv,fun j x => (f j x,g j x),
    fun j => ?_,?_,?_⟩
  · filter_upwards [hf j,hg j] with w hw he using hw.prodMk he
  · intro δ hd ε hε
    filter_upwards [ha _ hd _ (half_pos hε),hu _ hd _ (half_pos hε)] with j hj hk
    filter_upwards [hj,hk] with n hn hn' using bad_pair hn hn'
  intro δ hd ε hε
  filter_upwards [hb _ hd _ (half_pos hε),hv _ hd _ (half_pos hε)] with j hj hk using bad_pair hj hk

omit [BorelSpace D] in
theorem exact_map (hl : WeakLimit μ X P Y) {f : E → D} (hm : Measurable f)
    (hc : ∀ᵐ w ∂P, ContinuousAt f (Y w)) :
    ApproxLaw μ X P Y (fun n w => f (X n w)) (fun w => f (Y w)) := by
  refine ⟨fun n => hm.comp (hl.meas n),hm.comp hl.limit,fun _ => f,fun _ => hc,?_,?_⟩
  all_goals
    intro δ hd ε hε
    simp [hd.not_gt,hε.le]

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace D]
  [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure P] in
theorem const (X : ∀ n, Ω n → E) (Y : W → E) (hm : ∀ n, Measurable (A n)) (b : D)
    (h : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (μ n).real {w | δ < dist (A n w) b}) atTop (𝓝 0)) :
    ApproxLaw μ X P Y A (fun _ => b) := by
  refine ⟨hm,measurable_const,fun _ _ => b,fun _ => ae_of_all _ fun _ => continuousAt_const,?_,?_⟩
  · exact fun _ hd _ hε => Eventually.of_forall fun _ => (h _ hd).eventually (ge_mem_nhds hε)
  intro δ hd ε hε
  simp [hd.not_gt,hε.le]

end ApproxLaw
end Kawasaki
