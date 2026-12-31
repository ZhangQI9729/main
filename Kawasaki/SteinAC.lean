import Kawasaki.SmallAngles

/-! §7, l:gaussian-ac. A direct proof by rotation and cylinder
approximation. No infinite-dimensional Fokker–Planck theorem is assumed. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r : J → ℝ} {X : Ω → J → ℝ} {g : J → Ω → ℝ} {A : Finset J}

theorem stein_ac (hu : ∀ i, 0 < u i) (hx : Measurable X)
    (h : ∀ S : Finset J, Stein P (S.restrict ∘ X) (fun i : S => u i) (fun i : S => g i))
    (hf : Summable (fun i => u i * ∫ z, g i z ^ 2 ∂P)) : P.map X ≪ product u := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h₀
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨A,r,hp,hr,hc⟩ := small_angles hf (fun i => mul_nonneg (hu i).le
    (integral_nonneg fun _ => sq_nonneg _)) hε
  let Q := (P.prod (product u)).map (rotate X r 1)
  have he : Q ≪ product u := rotate_ac hu hx hp hr
  have hq : Q.real s = 0 := by rw [measureReal_def,he h₀,ENNReal.toReal_zero]
  rw [← hq]
  apply cylinder_bound _ hs
  intro S T hT
  rw [Measure.map_map S.measurable_restrict hx]
  unfold Q
  rw [rotate_projection hx]
  have hb := (h S).finite_tv (fun i : S => r i) hT
  have hw : rotationCost P (fun i : S => u i) (fun i : S => r i) (fun i : S => g i) ≤ ε^2 := by
    rw [rotationCost]
    exact (Finset.sum_attach S (fun i => r i^2*(u i * ∫ z, g i z^2 ∂P))).trans_le (hc S)
  have ht := (abs_le.mp (hb.trans (Real.sqrt_le_iff.mpr ⟨hε.le,hw⟩))).1
  linarith

end Kawasaki.Reversal
