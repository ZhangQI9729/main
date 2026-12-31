import Kawasaki.HermiteSites
import Kawasaki.CriticalNoise

/-! Vanishing maximal and Besov errors at critical scaling, even with a separate real radius at each grid site. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hx : ∀ n, Chain ((K n).auxStationary (β n) (fluct_pos hd (1/2) (size n)).le
      (m n) (hv n) (hp n)) (μ n) (X n))
include h hf hn ha hg hd hm hk hβ hx

open scoped ENNReal

omit h hf ha hg hd hm hk hβ hx in
theorem site_cost_zero {q : ℝ} (hq : 4 < q) (A d : ℝ) :
    Tendsto (fun n => (Fintype.card (Grid (size n)):ℝ)^q⁻¹ *
      (A * amplitude d (1/2) (mesh (size n)) * width (size n)^8)) atTop (𝓝 0) := by
  have hp : 0 < q := by linarith
  have hb : 0 < 1/2-2/q := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have he := (scaled_log hn hb d 8).const_mul A
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with n
  have hs := mesh_pos (size n)
  have hq' : (mesh (size n)^2)⁻¹ ^ q⁻¹ = mesh (size n)^(-(2/q)) := by
    rw [inv_rpow (by positivity),rpow_neg hs.le,div_eq_mul_inv, rpow_mul hs.le,rpow_two]
  rw [mesh_card,hq',amplitude,amplitude,sub_eq_add_neg,rpow_add hs]
  ring

theorem critical_hermite {ρ : Plane → ℝ} (H : Cutoff ρ) {s p : ℝ}
    (hs : 0 ≤ s) (hp' : 1 ≤ p) {j : ℕ} (hj : j = 2 ∨ j = 3)
    {u : ∀ n, Grid (size n) → Grid (size n) → ℝ}
    (hu : ∀ n x, u n x = pointRow x ∨ ∃ J : ℝ, 1 ≤ J ∧ u n x = cutRow ρ J x)
    (T : ℕ → ℝ) :
    let Y n x := wickJumpError (hx n) 1 (amplitude d (1/2) (mesh (size n))) (u n x) (T n) j
    Tendsto (fun n => eLpNorm (fun w => ‖fun x => pastPeak (Y n x) (T n) w‖)
      (ENNReal.ofReal p) (μ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun w => gn ρ (-s) (fun x => Y n x (T n) w))
      (ENNReal.ofReal p) (μ n)) atTop (𝓝 0) := by
  intro Y
  let q := p + 5
  have hq : 4 < q := by unfold q; linarith
  have hq' : 2 ≤ q := by linarith
  have hpq : p ≤ q := by unfold q; linarith
  obtain ⟨c,B,_,_,hc⟩ := h.critical_scale hf hn ha hg hd hm hk hβ
  obtain ⟨V,hV,hG⟩ := Auxiliary.grid_sup H hs
  let L := hermiteCost H (d^4) (2*a*d^2*A) B c q
  have he := site_cost_zero hn hq L d
  have he' := he.const_mul V
  rw [mul_zero] at he'
  constructor
  · have hl := (ENNReal.tendsto_ofReal he)
    rw [ENNReal.ofReal_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hc] with n kn
    obtain ⟨hi,hb,_⟩ := site_correction (hx n) kn H hq' hpq (hu n) (T n) hj
    rw [← ofReal_lpNorm hi]
    exact ENNReal.ofReal_le_ofReal hb
  have hl := (ENNReal.tendsto_ofReal he')
  rw [ENNReal.ofReal_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hc,hn.eventually (eventually_ge_atTop 16)] with n kn hn'
  obtain ⟨hi,hb⟩ := grid_correction (hx n) kn H hq' hpq (hu n) (T n) hj hV.le (hG _ hn')
  rw [← ofReal_lpNorm hi]
  exact ENNReal.ofReal_le_ofReal hb

end Kawasaki.RadialProfile

