import Kawasaki.WindowPast

/-! Extending a martingale on [0,T] by its endpoint values. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓖 : Filtration ℝ m} {N : ℝ → W → ℝ} {T : ℝ}

def clipTime (T t : ℝ) : ℝ := min (max 0 t) T

theorem clipTime_mem (hT : 0 ≤ T) (t : ℝ) : clipTime T t ∈ Icc 0 T :=
  ⟨le_min (le_max_left _ _) hT,min_le_right _ _⟩

theorem clipTime_eq {t : ℝ} (ht : t ∈ Icc 0 T) : clipTime T t = t := by
  rw [clipTime,max_eq_right ht.1,min_eq_left ht.2]

def OnWindow (P : Measure W) (𝓖 : Filtration ℝ m) (T : ℝ) (N : ℝ → W → ℝ) :=
  Martingale (fun t => N (clipTime T t)) 𝓖 P

theorem OnWindow.completed (h : OnWindow P 𝓖 T N) :
    OnWindow P.completion (completedPast P 𝓖) T (fun t => N t ∘ project P) :=
  completed_martingale h

theorem martingale_window (hT : 0 ≤ T) (h₀ : N 0 = 0)
    (had : ∀ s ∈ Icc 0 T, Measurable[𝓖 s] (N s))
    (hi : ∀ s ∈ Icc 0 T, Integrable (N s) P)
    (he : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ A, MeasurableSet[𝓖 s] A →
      (∫ w in A, N s w ∂P) = ∫ w in A, N t w ∂P) :
    OnWindow P 𝓖 T N := by
  have hm : StronglyAdapted 𝓖 (fun t => N (clipTime T t)) := by
    intro s
    rcases le_total 0 s with hs|hs
    · have hl : clipTime T s ≤ s := (min_le_left _ _).trans_eq (max_eq_right hs)
      exact ((had _ (clipTime_mem hT s)).mono (𝓖.mono hl) le_rfl).stronglyMeasurable
    change StronglyMeasurable[𝓖 s] (N (clipTime T s))
    rw [clipTime,max_eq_left hs,min_eq_left hT,h₀]
    exact stronglyMeasurable_zero
  refine ⟨hm,fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓖.le s) (hi _ (clipTime_mem hT t))
    (fun _ _ _ => (hi _ (clipTime_mem hT s)).integrableOn) ?_ (hm s).aestronglyMeasurable).symm
  intro A hA _
  rcases le_total s T with hs|hs
  · have hl : s ≤ clipTime T s := le_min (le_max_right _ _) hs
    exact he _ _ (clipTime_mem hT s).1 (min_le_min (max_le_max le_rfl hst) le_rfl)
      (clipTime_mem hT t).2 A (𝓖.mono hl _ hA)
  rw [clipTime,clipTime,min_eq_right (hs.trans (le_max_right _ _)),
    min_eq_right ((hs.trans hst).trans (le_max_right _ _))]

theorem OnWindow.eq {s t : ℝ} (h : OnWindow P 𝓖 T N) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) {A : Set W} (ha : MeasurableSet[𝓖 s] A) :
    (∫ w in A, N s w ∂P) = ∫ w in A, N t w ∂P := by
  have he := Martingale.setIntegral_eq h hst ha
  rwa [clipTime_eq (show s ∈ Icc 0 T from ⟨hs,hst.trans ht⟩),
    clipTime_eq (show t ∈ Icc 0 T from ⟨hs.trans hst,ht⟩)] at he

end Kawasaki
