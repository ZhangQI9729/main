import Kawasaki.EnergyDomain

/-! The measurable inverse of the observation, extended by zero outside its range. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}

section Inversion
variable {X Y : Type} [Zero X] {S : Set X} {F : X → Y}

open Classical in
def undo (F : X → Y) (S : Set X) (y : Y) : X :=
  if h : y ∈ F '' S then Classical.choose h else 0

theorem undo_image {y : Y} (h : y ∈ F '' S) : undo F S y ∈ S ∧ F (undo F S y) = y := by
  rw [undo,dif_pos h]
  exact Classical.choose_spec h

theorem undo_on (h : InjOn F S) {x : X} (hx : x ∈ S) : undo F S (F x) = x :=
  let he := undo_image (mem_image_of_mem F hx)
  h he.1 hx he.2

theorem undo_meas [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X]
    [MeasurableSpace.CountablySeparated Y] (hs : MeasurableSet S) (hf : Measurable F)
    (hi : InjOn F S) : Measurable (undo F S) := by
  intro A hA
  have he : undo F S ⁻¹' A = F '' (S ∩ A) ∪ ((F '' S)ᶜ ∩ (fun _ : Y => (0 : X)) ⁻¹' A) := by
    ext y
    by_cases hy : y ∈ F '' S
    · obtain ⟨x,hx,rfl⟩ := hy
      simp only [mem_preimage,undo_on hi hx,mem_union,mem_inter_iff,mem_compl_iff,
        not_true_eq_false,mem_image_of_mem F hx,false_and,or_false]
      exact ⟨fun ha => ⟨x,⟨hx,ha⟩,rfl⟩,fun ⟨z,⟨hz,ha⟩,e⟩ => hi hz hx e ▸ ha⟩
    have hz : y ∉ F '' (S ∩ A) := fun h => hy (image_mono inter_subset_left h)
    simp [undo,hy,hz]
  rw [he]
  exact ((hs.inter hA).image_of_measurable_injOn hf (hi.mono inter_subset_left)).union
    ((hs.image_of_measurable_injOn hf hi).compl.inter (measurable_const hA))

end Inversion

def legal (ht : 0 ≤ T) (H : Cutoff ρ) (M D ν A χ : ℝ) (φ : ℕ → ℕ) :=
  input ht D ν A χ φ '' usable ht H M D χ φ

def decode (ht : 0 ≤ T) (H : Cutoff ρ) (M D ν A χ : ℝ) (φ : ℕ → ℕ) :=
  undo (input ht D ν A χ φ) (usable ht H M D χ φ)

theorem usable_inj (ht : 0 ≤ T) (hn : 0 < ν) (hφ : StrictMono φ) :
    InjOn (input ht D ν A χ φ) (usable ht H M D χ φ) :=
  (input_inj ht hn hφ).mono (fun _ h => h.1)

theorem legal_meas (ht : 0 ≤ T) (H : Cutoff ρ) (M D A χ : ℝ) (hn : 0 < ν)
    (hφ : StrictMono φ) : MeasurableSet (legal ht H M D ν A χ φ) :=
  (usable_meas _ _ _ _ _ _).image_of_measurable_injOn (input_meas _ _ _ _ _ _ _)
    (usable_inj ht hn hφ)

theorem decode_meas (ht : 0 ≤ T) (H : Cutoff ρ) (M D A χ : ℝ) (hn : 0 < ν)
    (hφ : StrictMono φ) : Measurable (decode ht H M D ν A χ φ) :=
  undo_meas (usable_meas _ _ _ _ _ _) (input_meas _ _ _ _ _ _ _) (usable_inj ht hn hφ)

theorem decode_input (ht : 0 ≤ T) (hn : 0 < ν) (hφ : StrictMono φ)
    {p : Paths H T} (hp : p ∈ usable ht H M D χ φ) :
    decode ht H M D ν A χ φ (input ht D ν A χ φ p) = p :=
  undo_on (usable_inj ht hn hφ) hp

theorem decode_legal (ht : 0 ≤ T) {key : Phase × Noise T} (h : key ∈ legal ht H M D ν A χ φ) :
    let p := decode ht H M D ν A χ φ key
    p ∈ usable ht H M D χ φ ∧ input ht D ν A χ φ p = key :=
  undo_image h

end Kawasaki.Energy

