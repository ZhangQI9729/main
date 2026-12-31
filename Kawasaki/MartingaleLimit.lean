import Kawasaki.WindowMartingale

/-! A martingale convergence criterion. At fixed t the joint law
of the whole path and the scalar at t suffices. Past path restriction
is continuous at continuous limiting paths. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)] {W : Type} [m : MeasurableSpace W]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [MetricSpace E] {T : ℝ}
    {X : ∀ n, Ω n → DPath T E} {Y : W → DPath T E}
    {M : ∀ n, ℝ → Ω n → ℝ} {N : ℝ → W → ℝ}
    {𝓕 : ∀ n, Filtration ℝ (mΩ n)} {𝓖 : Filtration ℝ m}

def DPath.take {s : ℝ} (hs : s ≤ T) : DPath T E → DPath s E :=
  cut LipschitzWith.id hs

structure PathObservation (𝓕 : ∀ n, Filtration ℝ (mΩ n)) (X : ∀ n, Ω n → DPath T E)
    (𝓖 : Filtration ℝ m) (Y : W → DPath T E) : Prop where
  cont : ∀ w, Continuous (Y w).val
  pre : ∀ s : ℝ, 0 ≤ s → ∀ hs : s ≤ T, ∀ n, Measurable[𝓕 n s] (DPath.take hs ∘ X n)
  limit : ∀ s : ℝ, 0 ≤ s → ∀ hs : s ≤ T, Measurable (DPath.take hs ∘ Y)
  past : ∀ s : ℝ, 0 ≤ s → ∀ hs : s ≤ T,
    𝓖 s ≤ MeasurableSpace.comap (DPath.take hs ∘ Y) inferInstance

namespace PathObservation
variable (h : PathObservation 𝓕 X 𝓖 Y)
include h

theorem restrict {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ T) (hl : JointAt μ X P Y M N t) :
    JointAt μ (fun n => DPath.take hs' ∘ X n) P (DPath.take hs' ∘ Y) M N t := by
  refine ⟨hl.1.mapping (fun v => (DPath.take hs' v.1,v.2)) (fun n => ?_)
    ((h.limit s hs hs').prodMk hl.1.limit.snd)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun _ => rfl) (ae_of_all _ fun w => ?_),hl.2⟩
  · exact ((h.pre s hs hs' n).mono ((𝓕 n).le s) le_rfl).prodMk (hl.1.meas n).snd
  exact ((DPath.cut_continuousAt LipschitzWith.id hs' (h.cont w)).comp_of_eq
    (continuous_fst.continuousAt (x := (Y w,N t w))) rfl).prodMk continuous_snd.continuousAt

theorem martingale (hT : 0 ≤ T) (hm : ∀ n, Martingale (M n) (𝓕 n) (μ n))
    (hl : ∀ t ∈ Icc 0 T, JointAt μ X P Y M N t)
    (h₀ : N 0 = 0) (had : ∀ s ∈ Icc 0 T, Measurable[𝓖 s] (N s)) :
    OnWindow P 𝓖 T N := by
  apply martingale_window hT h₀ had (fun s hs => (hl s hs).integrable)
  intro s t hs hst ht A hA
  obtain ⟨B,hb,rfl⟩ := h.past s hs (hst.trans ht) A hA
  exact past_limit hm hst (h.pre s hs (hst.trans ht))
    (h.restrict hs (hst.trans ht) (hl s ⟨hs,hst.trans ht⟩))
    (h.restrict hs (hst.trans ht) (hl t ⟨hs.trans hst,ht⟩)) hb EventuallyEq.rfl

end PathObservation
end Kawasaki
