import Kawasaki.EnergyMixedBounds

/-! Canonical weak products by completion in H¹, stable under perturbation of the rough factor. -/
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
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {a d : ℝ} {φ₁ : ℕ → ℕ}

def mixedRead (M L : ℝ) (i : RealMode) (p q : Phase) (z : Rough H) :=
  limUnder atTop (fun m => mixedAt ρ M L m i p q (data z))

theorem mixed_limit (hp : H1 p) (hq : H1 q) (hz : RealSpectrum (data z))
    (M L : ℝ) (i : RealMode) :
    Tendsto (fun m => mixedAt ρ M L m i p q (data z)) atTop (𝓝 (mixedRead M L i p q z)) := by
  obtain ⟨C,h⟩ := test_bound H
  suffices hC : CauchySeq (fun m => mixedAt ρ M L m i p q (data z)) by
    obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete hC
    rwa [mixedRead,hG.limUnder_eq]
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let b := mixedCost H C i * ‖z‖
  have hl := (((hp.hTail_zero).const_mul b).mul_const (hSize L q)).add
    ((hq.hTail_zero).const_mul (b*hSize M p))
  rw [mul_zero,zero_mul,mul_zero,add_zero] at hl
  obtain ⟨R,hR,hr⟩ := ((eventually_gt_atTop 0).and (hl.eventually_lt_const hε)).exists
  refine ⟨R,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (h.mixed_gap hp hq hz hR hm hn M L i) hr

theorem mixed_stable (hp : H1 p) (hq : H1 q) (hz : RealSpectrum (data z))
    {F : ℕ → Rough H} (hf : ∀ᶠ n in atTop, RealSpectrum (data (F n)))
    (hl : Tendsto F atTop (𝓝 z)) (hφ : Tendsto φ atTop atTop)
    (M L : ℝ) (i : RealMode) :
    Tendsto (fun n => mixedAt ρ M L (φ n) i p q (data (F n))) atTop
      (𝓝 (mixedRead M L i p q z)) := by
  obtain ⟨C,h⟩ := test_bound H
  have hu := ((((hl.sub_const z).norm.const_mul (mixedCost H C i)).mul_const
    (hSize M p)).mul_const (hSize L q))
  rw [sub_self,norm_zero,mul_zero,zero_mul,zero_mul] at hu
  apply ((mixed_limit hp hq hz M L i).comp hφ).congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hf,hφ.eventually (eventually_gt_atTop 0)] with n he hn
  have hr : RealSpectrum (data (F n - z)) := by
    intro k
    rw [data_sub,Pi.sub_apply,Pi.sub_apply,he,hz,map_sub]
  rw [dist_comm]
  simpa only [Real.dist_eq,Function.comp_apply,data_sub,mixedAt_sub] using h.mixed hp hq hr hn M L i

end Kawasaki.Energy

