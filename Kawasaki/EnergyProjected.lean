import Kawasaki.EnergyPathEnergy

/-! Projected estimates and the series of integrated Fourier energies. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}

theorem Spends.grad_bound (h : Spends ht ρ ν χ X B) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hJ : 0 < J) :
    ∫ t, gradAt ρ J (unfoldPath ht X t) ∂timeLaw T ≤ B/ν := by
  apply (le_div_iff₀' hn).mpr
  rw [← integral_const_mul]
  refine le_trans ?_ (h J hJ)
  exact integral_mono ((time_int ((gradAt_cont ρ _).comp (unfold_cont ht X)) T).const_mul _)
    (time_int ((fee_cont ρ ν χ _).comp (unfold_cont ht X)) T)
    (fun _ => le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))

theorem Spends.fourth_bound (h : Spends ht ρ ν χ X B) (hn : 0 < ν) (hc : 0 < χ)
    (hJ : 0 < J) :
    ∫ t, fourthAt ρ J (unfoldPath ht X t) ∂timeLaw T ≤ B/(χ/2) := by
  apply (le_div_iff₀' (half_pos hc)).mpr
  rw [← integral_const_mul]
  refine le_trans ?_ (h J hJ)
  exact integral_mono ((time_int ((fourthAt_cont ρ _).comp (unfold_cont ht X)) T).const_mul _)
    (time_int ((fee_cont ρ ν χ _).comp (unfold_cont ht X)) T)
    (fun _ => le_add_of_nonneg_left (mul_nonneg hn.le (grad_nn _ _)))

def modeCost (p : Phase) (i : RealMode) := rate i * amplitudes p i ^ 2

theorem modeCost_nn (p : Phase) (i : RealMode) : 0 ≤ modeCost p i :=
  mul_nonneg (rate_pos _).le (sq_nonneg _)

theorem modeCost_cont (i : RealMode) : Continuous (fun p => modeCost p i) :=
  continuous_const.mul ((continuous_const.mul (phase_eval i)).pow 2)

theorem low_cost (H : Cutoff ρ) (hJ : 0 < J) {S : Finset RealMode} (hs : S ⊆ cut J)
    (p : Phase) : ∑ i ∈ S, modeCost p i ≤ gradAt ρ J p := by
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (hs.trans (cut_subset (by omega : J ≤ 2*J))) (fun i _ _ =>
      mul_nonneg (rate_pos i).le (sq_nonneg _)))
  exact Finset.sum_le_sum fun i hi => by
    rw [row,filterMode,H.one (by positivity : 0 < (J:ℝ)) (mem_cut.mp (hs hi)),
      one_mul,spectrum_read]; exact le_rfl

theorem Spends.h1_sum (h : Spends ht ρ ν χ X B) (H : Cutoff ρ) (hn : 0 < ν) (hc : 0 ≤ χ) :
    let f := fun i => ∫ t, modeCost (unfoldPath ht X t) i ∂timeLaw T
    Summable f ∧ ∑' i, f i ≤ B/ν := by
  intro f
  have hn' : 0 ≤ f := fun _ => integral_nonneg (fun _ => modeCost_nn _ _)
  have hb (S : Finset RealMode) : ∑ i ∈ S, f i ≤ B/ν := by
    obtain ⟨J,hJ,hs⟩ := ((eventually_gt_atTop 0).and
      ((eventually_all_finset S).mpr fun i _ => Reversal.eventual_cut i)).exists
    have hi i (_ : i ∈ S) := time_int ((modeCost_cont i).comp (unfold_cont ht X)) T
    unfold f
    erw [← integral_finset_sum S hi]
    exact (integral_mono (integrable_finset_sum S hi)
      (time_int ((gradAt_cont ρ J).comp (unfold_cont ht X)) T)
      (fun _ => low_cost H hJ (fun i hi => hs i hi) _)).trans (h.grad_bound hn hc hJ)
  exact ⟨summable_of_sum_le hn' hb,Real.tsum_le_of_sum_le hn' hb⟩

end Kawasaki.Energy

