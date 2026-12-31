import Kawasaki.EnergyProjectedWork

/-! Shift of the finite Hermite fields by the prescribed mass, with a common norm bound. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z u r x y : Grid N → ℝ} {C D F R Z : ℝ} {B P U G L E : ℝ}
open Auxiliary (cx gn)

open Auxiliary (gn_one gn_add gn_scale)

def meanLoad (M B : ℝ) :=
  max (|M| + B) (max (|M^2| + |2*M| * B + B)
    (|M^3| + |3*M^2| * B + |3*M| * B + B))

theorem size_const (H : Cutoff ρ) (y : ℝ) (N : ℕ) :
    size ρ (fun _ : Grid N => y) ≤ |y| := by
  have he := (gn_scale ρ (-(1/8)) y (1 : Grid N → ℝ)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (gn_one H _ N))
  simpa only [Pi.one_apply,mul_one] using he

theorem size_mul_bound (hz : size ρ z ≤ B) (y : ℝ) :
    size ρ (fun i => y*z i) ≤ |y| * B :=
  (gn_scale ρ _ _ _).trans (mul_le_mul_of_nonneg_left hz (abs_nonneg _))

theorem size_plus {B' : ℝ} (hz : size ρ z ≤ B) (hw : size ρ w ≤ B') :
    size ρ (z+w) ≤ B+B' :=
  (gn_add _ _ _ _).trans (add_le_add hz hw)

theorem mean_load (H : Cutoff ρ) (M : ℝ) (hz : size ρ z ≤ B)
    (hu : size ρ (poly 2 t z) ≤ B) (hv : size ρ (poly 3 t z) ≤ B) :
    let x := (fun _ : Grid N => M) + z
    size ρ x ≤ meanLoad M B ∧ size ρ (poly 2 t x) ≤ meanLoad M B ∧
      size ρ (poly 3 t x) ≤ meanLoad M B := by
  intro x
  have he : poly 2 t x = ((fun _ => M^2) + (fun i => 2*M*z i)) + poly 2 t z := by
    funext i
    simp only [x,poly,Pi.add_apply,H_two]
    ring
  have hf : poly 3 t x = ((fun _ => M^3) + (fun i => 3*M^2*z i)) +
      (fun i => 3*M*poly 2 t z i) + poly 3 t z := by
    funext i
    simp only [x,poly,Pi.add_apply,H_three,H_two]
    ring
  rw [he,hf]
  exact ⟨(size_plus (size_const H _ _) hz).trans (le_max_left _ _),
    (size_plus (size_plus (size_const H _ _) (size_mul_bound hz _)) hu).trans
      ((le_max_left _ _).trans (le_max_right _ _)),
    (size_plus (size_plus (size_plus (size_const H _ _) (size_mul_bound hz _))
      (size_mul_bound hu _)) hv).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Kawasaki.Energy

