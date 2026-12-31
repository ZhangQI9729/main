import Kawasaki.SliceConvergence
import Kawasaki.BorelVersions

/-! The state dependence of the Wick powers in FieldSolution is a
conclusion of e:solutionwick. Start with an arbitrary spacetime version. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
    {a d ν A χ M D T t : ℝ} {r : ℕ}
    {G G' : W × ℝ → Little H (-(1/8))}

section
variable {S E : Type} [MeasurableSpace S] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : ℕ → S → E}
    {X : W → S} {g : W → E}

omit [IsProbabilityMeasure P] in
theorem cauchy_map (hx : Measurable X) (hf : ∀ n, Measurable (f n))
    (hl : TendstoInMeasure P (fun n => f n ∘ X) atTop g) :
    CauchyInProbability (P.map X) f := by
  intro ε hε δ hδ
  have hh := half_pos hε
  have hd : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by simp)
  obtain ⟨N,hN⟩ := (ENNReal.tendsto_atTop_zero.mp
    (tendstoInMeasure_iff_dist.mp hl _ hh)) _ hd
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [Measure.map_apply hx (measurableSet_le measurable_const ((hf i).dist (hf j)))]
  apply le_trans (measure_mono _) ((measure_union_le _ _).trans
    ((add_le_add (hN i hi) (hN j hj)).trans (ENNReal.add_halves δ).le))
  intro x hu
  simp only [mem_preimage,mem_setOf,mem_union,Function.comp_apply] at hu ⊢
  by_contra! h
  linarith [dist_triangle_right (f i (X x)) (f j (X x)) (g x)]

end

def ProcessWick (P : Measure W) (Y : FieldVersions H W) (D : ℝ) (r : ℕ)
    (G : W × ℝ → Little H (-(1/8))) : Prop :=
  Measurable G ∧ ∀ T : ℝ, 0 ≤ T →
    (∀ᵐ w ∂P, MemLp (fun t => G (w,t)) 8 (volume.restrict (Ioc 0 T))) ∧
    TendstoInMeasure P (fun J => asTimeLp (volume.restrict (Ioc 0 T)) 8
      (wickField H (-1) (-(1/8)) D r J ∘ Y.base)) atTop
        (asTimeLp (volume.restrict (Ioc 0 T)) 8 G)

theorem ProcessWick.state_version (h : ProcessWick P Y D r G) :
    ∃ F : WickMap H, Measurable F ∧ SolutionWick P Y D r F ∧
      ∀ T : ℝ, 0 ≤ T → ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        G (w,t) = F (Y.base (w,t)) := by
  let f (n : ℕ) := wickField H (-1) (-(1/8)) D r n
  let τ (T : ℝ) := volume.restrict (Ioc 0 T)
  haveI : ∀ T, IsFiniteMeasure (τ T) := by intro T; unfold τ; infer_instance
  have hm : Measurable Y.base := Y.joint zero_lt_one
  have hf (n) : Continuous (f n) := wickField_cont _ _ _ _ _ _
  have hl (T : ℝ) (ht : 0 ≤ T) :
      TendstoInMeasure (P.prod (τ T)) (fun n => f n ∘ Y.base) atTop G :=
    Comparison.time_measure (fun n => (hf n).measurable.comp hm) h.1
      (fun n w => time_cont_lp ((hf n).comp (Y.state_cont zero_lt_one w)).continuousOn _)
      (h.2 T ht).1 (h.2 T ht).2
  obtain ⟨F,hF,u,hu,hc⟩ := borel_versions
    (fun i : ℕ => (P.prod (τ i)).map Y.base) f (fun n => (hf n).measurable)
    (fun i => cauchy_map hm (fun n => (hf n).measurable) (hl i (by positivity)))
  have he (T : ℝ) (_ht : 0 ≤ T) :
      ∀ᵐ w ∂P, ∀ᵐ t ∂τ T, G (w,t) = F (Y.base (w,t)) := by
    obtain ⟨i,hi⟩ := exists_nat_ge T
    have ha := ae_of_ae_map hm.aemeasurable (hc i).1
    have hc' : TendstoInMeasure (P.prod (τ i)) (fun j => f (u j) ∘ Y.base) atTop
        (F ∘ Y.base) := tendstoInMeasure_of_tendsto_ae
      (fun n => ((hf _).measurable.comp hm).aestronglyMeasurable) ha
    have heq := Measure.ae_ae_of_ae_prod (tendstoInMeasure_ae_unique
      ((hl i (by positivity)).comp hu.tendsto_atTop) hc')
    filter_upwards [heq] with w hw
    exact hw.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hi) le_rfl))
  refine ⟨F,hF,fun T ht => ?_,he⟩
  have hi : ∀ᵐ w ∂P, MemLp (fun t => F (Y.base (w,t))) 8 (τ T) := by
    filter_upwards [he T ht,(h.2 T ht).1] with w he' hi'
    exact (memLp_congr_ae he').mp hi'
  refine ⟨hi,TendstoInMeasure.congr (fun _ => EventuallyEq.rfl) ?_ (h.2 T ht).2⟩
  filter_upwards [he T ht,(h.2 T ht).1,hi] with w he' hi' hj
  rw [asTimeLp_eq hi',asTimeLp_eq hj]
  exact Lp.ext (hi'.coeFn_toLp.trans (EventuallyEq.trans he' hj.coeFn_toLp.symm))

end Kawasaki
