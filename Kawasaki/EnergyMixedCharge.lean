import Kawasaki.EnergyMixedQuarter
import Kawasaki.EnergyCubic

/-! The high cubic and the low test factor share an interpolating norm. The scale depends only on the enhanced noise. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z u r x y : Grid N → ℝ} {C D F R Z : ℝ} {B P U G L E : ℝ}
open Auxiliary (cx gn)

def roughBill (P D : ℝ) (v w : Grid N → ℝ) :=
  one v^2 + one w^2 + two (v*w)^2 + two (w*w)^2 + P^16*D

theorem mixed_budget (hP : 1 ≤ P) (hi : 0 ≤ D)
    (hv : two v^4 ≤ D*one v^2) (hw : two w^4 ≤ D*one w^2) :
    ∃ E, E^2 = roughBill P D v w ∧ one v ≤ E ∧ one w ≤ E ∧
      two v*P^4 ≤ E ∧ two w*P^4 ≤ E ∧ two (v*w) ≤ E ∧ two (w*w) ≤ E := by
  obtain ⟨F,hF,hv',ht,hf⟩ := budget hP hi hv w
  obtain ⟨G,hG,hw',hu,hg⟩ := budget hP hi hw w
  rw [mul_comm w v] at hF hf
  have hf' : F ≤ √(roughBill P D v w) :=
    le_sqrt_of_sq_le (by rw [hF,roughBill]; linarith [sq_nonneg (one w),sq_nonneg (two (w*w))])
  have hg' : G ≤ √(roughBill P D v w) :=
    le_sqrt_of_sq_le (by rw [hG,roughBill]; linarith [sq_nonneg (one v),sq_nonneg (two (v*w))])
  exact ⟨_,sq_sqrt (by unfold roughBill; positivity),hv'.trans hf',hw'.trans hg',
    ht.trans hf',hu.trans hg',hf.trans hf',hg.trans hg'⟩

theorem Dual.mixed_charge (h : Dual ρ C) (hN : 16 ≤ N) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hv : two v^4 ≤ D*one v^2) (hw : two w^4 ≤ D*one w^2) (hi : 0 ≤ D)
    (hz : size ρ z ≤ R) (hu : size ρ u ≤ R)
    (hP : 1 ≤ P) (ha : threshold C ν χ * R ≤ P) :
    6*χ*(|dot (v*w*w) z| + |dot (v*w) u|) ≤
      2*fraction ν χ*roughBill P D v w := by
  obtain ⟨E,hE,hv₁,hw₁,hv₂,hw₂,he,hf⟩ := mixed_budget hP hi hv hw
  have ht := zero_le_one.trans (threshold_ge h.pos hn hc)
  have ht' : P ≤ P^2 := le_self_pow₀ hP (by decide)
  have h₁ := charge (E:=E) (c:=dot (v*w*w) z) hn hc h.pos (zero_lt_one.trans_le hP)
    (size_nonneg _ _) ((mul_le_mul_of_nonneg_left hz ht).trans ha) (by
      apply h.rough N hN _ _ _ _ (zero_le_one.trans hP)
      rw [cx_mul,cx_mul]
      unfold two at he hf
      rw [cx_mul] at he hf
      exact cube_quarter hP hv₁ hw₁ hw₂ he hf)
  have h₂ := charge (E:=E) (c:=dot (v*w) u) hn hc h.pos (zero_lt_one.trans_le (hP.trans ht'))
    (size_nonneg _ _) ((mul_le_mul_of_nonneg_left hu ht).trans (ha.trans ht')) (by
      apply h.rough N hN _ _ _ _ (sq_nonneg _)
      rw [cx_mul]
      exact cross_quarter hP hv₁ hw₁ hv₂ hw₂)
  rw [← hE]
  linarith only [h₁,h₂]

end Kawasaki.Energy

