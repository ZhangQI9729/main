import Kawasaki.MeasurableComparison

/-! The Borel domain of continuous paths on which the canonical
Wick powers, defined by the shared subsequence, have finite time norms. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {P' : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : FieldVersions H W} {Y' : FieldVersions H W'} {U V U' V' : WickMap H}
    {T M d : ℝ} {φ : ℕ → ℕ} {r : ℕ}

variable (ht : 0 ≤ T)

abbrev Paths (H : Cutoff ρ) (T : ℝ) := C(Window T,Rough H)

def extend (x : Paths H T) (t : ℝ) := x (DPath.point ht t)

theorem at_window (x : Paths H T) (r : Window T) : extend ht x r = x r := by
  rw [extend,show DPath.point ht r.val = r from Subtype.ext (clipTime_eq r.property)]

theorem extend_cont (x : Paths H T) : Continuous (extend ht x) :=
  x.continuous.comp (DPath.point_cont ht)

def selected (H : Cutoff ρ) (D : ℝ) (φ : ℕ → ℕ) (r : ℕ) :=
  version H D φ r ∘ lower H

def values (D : ℝ) (φ : ℕ → ℕ) (r : ℕ) (x : Paths H T) :=
  selected H D φ r ∘ extend ht x

def valid (H : Cutoff ρ) (M D : ℝ) (φ : ℕ → ℕ) : Set (Paths H T) :=
  {x | FixedMass (extend ht x) T M ∧
    Regular T D φ (extend ht x) (values ht D φ 2 x) (values ht D φ 3 x)}

theorem selected_meas (H : Cutoff ρ) (D : ℝ) (φ : ℕ → ℕ) (r : ℕ) :
    Measurable (selected H D φ r) := (version_meas _ _ _ _).comp (lower_cont _).measurable

theorem mass_closed (H : Cutoff ρ) (M : ℝ) :
    IsClosed {x : Paths H T | FixedMass (extend ht x) T M} := by
  simp only [FixedMass,Set.setOf_forall]
  refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  have hc : Continuous (fun x : Paths H T => coeff H roughOrder (extend ht x t)) :=
    (continuous_pi (coeff_cont H _)).comp (continuous_eval_const _)
  exact (isClosed_eq ((continuous_apply 0).comp hc) continuous_const).inter
    (real_closed.preimage hc)

variable [MeasurableSpace (Paths H T)] [BorelSpace (Paths H T)]

theorem extend_joint : Measurable (fun z : Paths H T × ℝ => extend ht z.1 z.2) :=
  (continuous_fst.eval ((DPath.point_cont ht).comp continuous_snd)).measurable

theorem values_joint (D : ℝ) (φ : ℕ → ℕ) (r : ℕ) :
    Measurable (fun z : Paths H T × ℝ => values ht D φ r z.1 z.2) :=
  (selected_meas _ _ _ _).comp (extend_joint ht)

theorem points (H : Cutoff ρ) (D : ℝ) (φ : ℕ → ℕ) :
    MeasurableSet {x | AtPoint H D φ x (version H D φ 2 x) (version H D φ 3 x)} := by
  have he (l : ℕ) := measurableSet_tendsto_fun (l := atTop)
    (f := fun n => wickField H (-1) roughOrder D l (φ n))
    (fun _ => (wickField_cont _ _ _ _ _ _).measurable) (version_meas H D φ l)
  exact (he 2).inter (he 3)

theorem point_meas (D : ℝ) (φ : ℕ → ℕ) :
    MeasurableSet {x : Paths H T | ∀ᵐ t ∂timeLaw T,
      AtPoint H D φ (lower H (extend ht x t)) (values ht D φ 2 x t) (values ht D φ 3 x t)} := by
  have hu := (lower_cont H).measurable.comp (extend_joint (H := H) ht)
  exact ae_set (τ := timeLaw T) (p := fun z : Paths H T × ℝ =>
    AtPoint H D φ (lower H (extend ht z.1 z.2)) (values ht D φ 2 z.1 z.2)
    (values ht D φ 3 z.1 z.2)) ((points H D φ).preimage hu)

theorem valid_meas (M D : ℝ) (φ : ℕ → ℕ) : MeasurableSet (valid ht H M D φ) := by
  have hl (i : ℕ) := lp_set (τ := timeLaw T) (values_joint (H := H) ht D φ i)
  have he : valid ht H M D φ = {x | FixedMass (extend ht x) T M} ∩
      ({x | MemLp (values ht D φ 2 x) 8 (timeLaw T)} ∩
       ({x | MemLp (values ht D φ 3 x) 8 (timeLaw T)} ∩
        {x | ∀ᵐ t ∂timeLaw T, AtPoint H D φ (lower H (extend ht x t))
          (values ht D φ 2 x t) (values ht D φ 3 x t)})) := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.square,h.2.cube,h.2.point⟩,
      fun h => ⟨h.1,extend_cont ht _,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  rw [he]
  exact (mass_closed ht H M).measurableSet.inter ((hl 2).inter ((hl 3).inter (point_meas ht D φ)))

end Kawasaki.Comparison

