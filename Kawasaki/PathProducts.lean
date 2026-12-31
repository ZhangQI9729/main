import Kawasaki.ProductLimit

/-! Common versions of countably many limits. Modify all coordinates
on the same null set so that continuity and joint closure hold pointwise. -/
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology
noncomputable section
namespace Kawasaki

theorem rectify {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {p : W → Prop} (hp : ∀ᵐ w ∂P, p w) :
    ∃ f : W → W, Measurable f ∧ f =ᵐ[P] id ∧ ∀ w, p (f w) := by
  classical
  obtain ⟨w₀,hw⟩ := hp.exists
  obtain ⟨A,ha,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  refine ⟨A.piecewise (fun _ => w₀) id,measurable_const.piecewise hm measurable_id,?_,fun w => ?_⟩
  · filter_upwards [show ∀ᵐ w ∂P, w ∉ A by simpa [ae_iff] using hz] with w hw'
    exact piecewise_eq_of_notMem _ _ _ hw'
  by_cases he : w ∈ A
  · rwa [piecewise_eq_of_mem _ _ _ he]
  rw [piecewise_eq_of_notMem _ _ _ he]
  exact of_not_not fun hn => he (ha hn)

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {E : ℕ → Type} [∀ i, MetricSpace (E i)] {T : ℕ → ℝ}

theorem path_product_limit (X : ∀ n, Ω n → ∀ i, DPath (T i) (E i))
    (hs : ∀ i n, IsSeparable (range fun w => X n w i))
    (ht : ∀ i, CTight μ (fun n w => X n w i)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MeasurableSpace W) (P : Measure W)
      (_ : IsProbabilityMeasure P) (Y : W → ∀ i, DPath (T i) (E i)), StrictMono φ ∧
      (∀ i, WeakLimit (Ω := fun n => Ω (φ n)) (fun n => μ (φ n))
        (fun n w => X (φ n) w i) P (fun w => Y w i)) ∧
      ∀ w, Y w ∈ closure (⋃ n, range (X n)) ∧ ∀ i, Continuous (Y w i).val := by
  obtain ⟨φ,W,m,P,hP,Y,hφ,hl,he⟩ := product_limit X
    (fun n i => (ht i).meas n) hs (fun i => (ht i).tight)
  have hc (i) : ∀ᵐ w ∂P, Continuous (Y w i).val := (ht i).limits hφ.tendsto_atTop (hl i)
  obtain ⟨f,hf,hf',hg⟩ := rectify (he.and (ae_all_iff.mpr hc))
  refine ⟨φ,W,m,P,hP,Y ∘ f,hφ,fun i => ?_,hg⟩
  exact (hl i).mapping id (hl i).meas ((hl i).limit.comp hf)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl)
    (hf'.mono fun _ hw => congrArg (fun w => Y w i) hw)
    (ae_of_all _ fun _ => continuousAt_id)

theorem closure_agree {A D : Type} [TopologicalSpace A] [TopologicalSpace D] [T2Space D]
    {B : Set A} {x : A} (hx : x ∈ closure B)
    {f g : A → D} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (he : EqOn f g B) :
    f x = g x := by
  have ht : Tendsto (fun y => (f y,g y)) (𝓝 x) (𝓝 (f x,g x)) := hf.prodMk_nhds hg
  exact isClosed_diagonal.mem_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.mp hx).mono fun _ hy => he hy) ht

end Kawasaki
