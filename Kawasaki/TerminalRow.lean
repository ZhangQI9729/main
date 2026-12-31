import Kawasaki.RowIntegral
import Kawasaki.NoisePowers

/-! The row traced backward from a terminal observation. The Kac factor
and the fluctuation normalization are subsequently applied by loading. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}

theorem lag_preserving (t : ℝ) :
    MeasurePreserving (fun s => t-s) (volume.restrict (Set.Iic t))
      (volume.restrict (Set.Ioi (0:ℝ))) := by
  have he : (fun s => t-s) ⁻¹' (Set.Ioi (0:ℝ)) = Set.Iio t := by ext; simp
  have hp := (volume.measurePreserving_sub_left t).restrict_preimage (s := Set.Ioi 0) measurableSet_Ioi
  rw [he,Measure.restrict_congr_set Iio_ae_eq_Iic] at hp
  exact hp

theorem lag_integral (t : ℝ) (f : ℝ → ℝ) :
    (∫ s in Set.Iic t, f (t-s)) = ∫ s in Set.Ioi (0:ℝ), f s :=
  (lag_preserving t).integral_comp (MeasurableEquiv.subLeft t).measurableEmbedding f

theorem advance_scale (K : Kac (Grid N)) (Q θ : ℝ) (u : Grid N → ℝ) (t s : ℝ) :
    advance K Q θ (s • u) t = s • advance K Q θ u t := by
  have he (j : Directions N) : expandGrid (s • u) j = s * expandGrid u j := by
    unfold expandGrid
    change (if j.2 then (hat (fun x => s*u x) j.1.val).re else
      (hat (fun x => s*u x) j.1.val).im) = _
    rw [hat_scale]
    split <;> simp
  simp only [advance,he,← map_smul]
  congr 1
  funext j
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem rowWeight_smul (K : Kac (Grid N)) (u : Grid N → ℝ) (t : ℝ) :
    rowWeight K (t • u) = t^2*rowWeight K u := by
  have he : K.apply (t • u) = t • K.apply u := by
    funext y
    simp only [Kac.apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm t]
  simp only [rowWeight,he,energy_eq,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,
    mass_smul,sq_abs]
  ring

def backward (K : Kac (Grid N)) (Q θ : ℝ) (u : Grid N → ℝ) (T s : ℝ) :=
  advance K Q θ (centerVec u) (T-s)

theorem backward_deriv (hk : K.TranslationInvariant) (Q θ : ℝ) (u : Grid N → ℝ) (T s : ℝ) :
    HasDerivAt (backward K Q θ u T) (-relax K Q θ (backward K Q θ u T s)) s := by
  simpa only [Function.comp_def,neg_smul,one_smul,backward] using
    (advance_deriv hk Q θ (centerVec u) (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)

theorem backward_cont (hk : K.TranslationInvariant) (Q θ : ℝ) (u : Grid N → ℝ) (T : ℝ) :
    Continuous (backward K Q θ u T) :=
  (advance_cont hk Q θ _).comp (continuous_const.sub continuous_id)

theorem backward_zero (hk : Stable K Q θ) (u : Grid N → ℝ) (T : ℝ) :
    Tendsto (backward K Q θ u T) atBot (𝓝 0) :=
  (advance_limit hk (centerVec u)).comp (f := fun s => T-s) (tendsto_atTop.mpr fun b =>
    (eventually_le_atBot (T-b)).mono fun _ h => by linarith)

theorem backward_variance (hk : K.TranslationInvariant) (ha : Stable K Q θ)
    (u : Grid N → ℝ) (T : ℝ) :
    IntegrableOn (fun s => 2*energy (K.apply (backward K Q θ u T s))) (Set.Iic T) ∧
    (∫ s in Set.Iic T, 2*energy (K.apply (backward K Q θ u T s))) = covariance K Q θ u := by
  obtain ⟨hi,hv⟩ := advance_variance hk ha (centerVec_sum u)
  exact ⟨((lag_preserving T).integrable_comp hi.aestronglyMeasurable).mpr hi,
    (lag_integral T (fun s => 2*energy (K.apply (advance K Q θ (centerVec u) s)))).trans
      (hv.trans (covariance_center K Q θ u))⟩

theorem Scale.backward_weight (a : Scale K β 1 Q δ m c B) (hR : 0 < R) (hu : Auxiliary.mass u ≤ R)
    (T : ℝ) :
    IntegrableOn (fun s => rowWeight K (backward K Q 1 u T s)) (Set.Iic T) ∧
    (∫ s in Set.Iic T, rowWeight K (backward K Q 1 u T s)) ≤ (2*R)^2*(potentialCost c B*width N) := by
  have hr : 0 < 2*R := by positivity
  let v := (2*R)⁻¹ • centerVec u
  have hv : v ∈ ball N := by
    refine ⟨by simp [v,← mul_sum,centerVec_sum],?_⟩
    unfold v
    rw [mass_smul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact (mass_center u).trans (by linarith)
  have he : (fun s => rowWeight K (backward K Q 1 u T s)) =
      fun s => (2*R)^2*rowWeight K (advance K Q 1 v (T-s)) := by
    funext s
    rw [← rowWeight_smul,← advance_scale,show (2*R) • v = centerVec u by
      exact smul_inv_smul₀ hr.ne' _]; rfl
  obtain ⟨hi,hv'⟩ := a.advance_weight hv
  rw [he,integral_const_mul,lag_integral T (fun s => rowWeight K (advance K Q 1 v s))]
  exact ⟨(((lag_preserving T).integrable_comp hi.aestronglyMeasurable).mpr hi).const_mul _,
    mul_le_mul_of_nonneg_left hv' (sq_nonneg _)⟩

end Kawasaki.Auxiliary
