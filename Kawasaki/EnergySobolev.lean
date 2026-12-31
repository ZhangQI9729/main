import Kawasaki.EnergyProjected

/-! The untruncated square-integrable H¹ seminorm in real Fourier coordinates. -/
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

def H1 (p : Phase) := Summable (modeCost p)
def gradFull (p : Phase) := ∑' i, modeCost p i

theorem Spends.h1 (h : Spends ht ρ ν χ X B) (H : Cutoff ρ) (hn : 0 < ν) (hc : 0 ≤ χ) :
    (∀ᵐ t ∂timeLaw T, H1 (unfoldPath ht X t)) ∧
    Integrable (fun t => gradFull (unfoldPath ht X t)) (timeLaw T) ∧
    ∫ t, gradFull (unfoldPath ht X t) ∂timeLaw T ≤ B/ν := by
  let f (i : RealMode) (t : ℝ) := modeCost (unfoldPath ht X t) i
  have hi (i) : Integrable (f i) (timeLaw T) :=
    time_int ((modeCost_cont i).comp (unfold_cont ht X)) T
  have hf (i t) : 0 ≤ f i t := modeCost_nn _ _
  obtain ⟨hs,hb⟩ := h.h1_sum H hn hc
  have hm (i) := (hi i).aemeasurable.ennreal_ofReal
  have he : ∫⁻ t, ∑' i, ENNReal.ofReal (f i t) ∂timeLaw T ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (hf _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hf i)) hs]
    exact ENNReal.ofReal_ne_top
  have ha : ∀ᵐ t ∂timeLaw T, Summable fun i => f i t := by
    filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) he] with t ht
    simpa only [ENNReal.toReal_ofReal (hf _ _)] using ENNReal.summable_toReal ht.ne
  refine ⟨ha,?_,?_⟩
  · apply (integrable_toReal_of_lintegral_ne_top (AEMeasurable.ennreal_tsum hm) he).congr
    filter_upwards [ha] with t hh
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hf i t) hh,
      ENNReal.toReal_ofReal (tsum_nonneg (fun i => hf i t))]
    rfl
  have hs' : Summable fun i => ∫ t, ‖f i t‖ ∂timeLaw T := by
    simpa only [Real.norm_of_nonneg (hf _ _)] using
      (show Summable fun i => ∫ t, f i t ∂timeLaw T from hs)
  exact (integral_tsum_of_summable_integral_norm hi hs').symm.trans_le hb

end Kawasaki.Energy

