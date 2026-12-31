import Kawasaki.EnergyHeatHolder
import Kawasaki.PowerChange

/-! Real homogeneity of the Besov product, including the iterated factors of Wick translations. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
open Finset
variable {k : Frequency} {j m : ℕ} {U : Spectrum}
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}


theorem smul_of_diff {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E → F}
    (hf : Continuous f) (he : ∀ x y, f (x-y) = f x - f y) (u : ℝ) (x : E) :
    f (u • x) = u • f x := by
  have h (a b : E) : f (a + b) = f a + f b := by
    rw [← sub_eq_iff_eq_add,← he,add_sub_cancel_right]
  exact map_real_smul (AddMonoidHom.mk' f h) hf u x

set_option maxHeartbeats 500000 in
theorem factor_smul (H : Cutoff ρ) (R : ProductRule γ s C)
    (u : ℝ) (v : Little H γ) (w : Little H s) (j : ℕ) :
    regularProduct R H (u • v) w j = u^j • regularProduct R H v w j := by
  have hl (x : Little H γ) (y : Little H s) :
      R.multiply H (u • x) y = u • R.multiply H x y := by
    apply smul_of_diff (f := fun z => R.multiply H z y)
    · have h : Continuous (fun z : Little H γ => (z,y)) := by fun_prop
      have he := (R.multiply_continuous H).comp h
      simpa only [Function.comp_def] using he
    intro a b
    apply coeff_injective H s
    rw [coeff_sub,R.multiply_coeff,R.multiply_coeff,R.multiply_coeff,coeff_sub]
    funext k
    exact productCoeff_sub_left (R.coeff_series H (little_bound _ _ _) (little_bound _ _ _) k)
      (R.coeff_series H (little_bound _ _ _) (little_bound _ _ _) k)
  have hr (c : ℝ) (x : Little H γ) (y : Little H s) :
      R.multiply H x (c • y) = c • R.multiply H x y := by
    apply smul_of_diff (f := R.multiply H x)
    · have h : Continuous (fun z : Little H s => (x,z)) := by fun_prop
      have he := (R.multiply_continuous H).comp h
      simpa only [Function.comp_def] using he
    intro a b
    apply coeff_injective H s
    rw [coeff_sub,R.multiply_coeff,R.multiply_coeff,R.multiply_coeff,coeff_sub]
    funext k
    exact productCoeff_sub_right (R.coeff_series H (little_bound _ _ _) (little_bound _ _ _) k)
      (R.coeff_series H (little_bound _ _ _) (little_bound _ _ _) k)
  induction j with
  | zero => simp [regularProduct]
  | succ j ih => rw [regularProduct,regularProduct,ih,hl,hr,smul_smul,← pow_succ']

theorem projectedModes_smul (H : Cutoff ρ) (K : ℝ) (n : ℕ) (V : Trajectory T) (u : ℝ) :
    projectedModes H K n (u • V) = u • projectedModes H K n V := by
  obtain ⟨L,hL⟩ := coeff_additive H K
  let S := AddMonoidHom.mk' (spectrum 0) (spectrum_split 0)
  have hS : Continuous S := spectrum_cont 0
  have hl : Continuous L := hL.symm ▸ continuous_pi (coeff_cont H K)
  ext1 t
  apply coeff_injective H K
  rw [projectedModes_coeff,ContinuousMap.smul_apply,ContinuousMap.smul_apply,
    diskPhase_smul,← hL,map_real_smul L hl,hL,projectedModes_coeff]
  exact map_real_smul S hS u _

end Kawasaki.Energy

