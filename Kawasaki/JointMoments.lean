import Kawasaki.DyadicCauchy

/-! Interchange of cutoff families and passage to a common
measurable representative. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] {F : Ω → E} {p n : ℕ} {r C : ℝ}

variable {G : Bool → ℕ → Ω → E}
namespace JointCauchy
variable (h : JointCauchy P G)
include h

omit [IsFiniteMeasure P] in
theorem fixed (b : Bool) : MomentCauchy P (G b) := by
  intro p hp ε he
  obtain ⟨N,hN⟩ := h p hp ε he
  exact ⟨N,fun i hi j hj => hN i hi j hj b b⟩

omit [IsFiniteMeasure P] in
theorem comp {W : Type} [MeasurableSpace W] {Q : Measure W} {f : W → Ω}
    (hf : MeasurePreserving f Q P) [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hg : ∀ b i, Measurable (G b i)) : JointCauchy Q (fun b i w => G b i (f w)) := by
  intro p hp ε hε
  obtain ⟨N,hN⟩ := h p hp ε hε
  refine ⟨N,fun i hi j hj b b' => ?_⟩
  have ht := hN i hi j hj b b'
  rw [← hf.map_eq,integral_map hf.measurable.aemeasurable
    ((((hg _ _).sub (hg _ _)).norm.pow_const p).aestronglyMeasurable)] at ht
  exact ht

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
theorem transfer (hm : ∀ b i, Measurable (G b i)) (hl : ∀ b i, AllLp P (G b i))
    {Y : Ω → E} (hy : Measurable Y) (hc : TendstoInMeasure P (G false) atTop Y)
    (b : Bool) : MomentLimit P (G b) Y := by
  obtain ⟨u,hu,hv⟩ := hc.exists_seq_tendsto_ae
  intro q hq
  have hq' := zero_le_one.trans hq
  apply tendsto_order.mpr
  refine ⟨fun c he => Eventually.of_forall fun i =>
    he.trans_le (integral_nonneg fun _ => by positivity),fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := h q hq _ (half_pos he)
  filter_upwards [eventually_ge_atTop N] with i hi
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  exact (fatou_moment (f := fun n z => ‖G b i z - G false (u n) z‖ ^ q)
    (fun n => ((hm _ _).sub (hm _ _)).norm.pow_const _) (fun _ _ => by positivity)
    (fun _ => ((hl _ _).sub (hl _ _)).norm_rpow hq')
    ((hu.tendsto_atTop.eventually (eventually_ge_atTop N)).mono fun n hn =>
      hN _ hi _ hn _ _) (((hm _ _).sub hy).norm.pow_const _) (hv.mono fun x hx =>
      (tendsto_const_nhds.sub hx).norm.rpow_const (.inr hq'))).2

end JointCauchy
end Kawasaki
