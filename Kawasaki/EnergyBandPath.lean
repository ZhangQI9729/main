import Kawasaki.EnergyGalerkinWork

/-! Finite energy and restriction of band-limited paths to shorter intervals. -/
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
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

theorem band_energy (ht : 0 ≤ T) (H : Cutoff ρ) (χ : ℝ) (hn : 0 < n)
    (hb : ∀ t, InBand n (X t)) : FiniteEnergy ht ρ χ X := by
  have he (s) : InBand n (unfoldPath ht X s) := hb _
  refine ⟨ae_of_all _ fun s => (he s).h1,?_,fun _ => ?_⟩
  · exact (time_int ((gradAt_cont ρ n).comp (unfold_cont ht X)) T).congr
      (ae_of_all _ fun s => (he s).gradient H hn le_rfl)
  let F : C(Window T,Space4) := ⟨_,(profile_cont ρ n).comp X.continuous⟩
  have hh := (profile_cont ρ n).comp (unfold_cont ht X)
  refine (MemLp.of_bound hh.aestronglyMeasurable ‖F‖
    (ae_of_all _ fun s => F.norm_coe_le_norm (DPath.point ht s))).ae_eq ?_
  exact ae_of_all _ fun s => (he s).profile_eq H hn le_rfl

theorem ProjectedShift.shorten_to (hx : ProjectedShift ht ρ D M ν A χ n p Z X)
    (ht' : 0 ≤ t) (h : t ≤ T) :
    ProjectedShift ht' ρ D M ν A χ n p (shorten h Z) (shorten h X) := by
  refine ⟨fun u => hx.band (includeTime h u),hx.start,fun i hi => ?_⟩
  have hm := (hx.equation i hi).restrict h
  have he : galSpeed ht ρ D M ν A χ n X (diskPath n Z) i =ᵐ[timeLaw t]
      galSpeed ht' ρ D M ν A χ n (shorten h X) (diskPath n (shorten h Z)) i := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [galSpeed,unfoldPath,ContinuousMap.add_apply,diskPath,ContinuousMap.coe_mk,
      Function.comp_apply,shorten,ContinuousMap.comp_apply,include_point ht' h (Ioc_subset_Icc_self hs)]
  refine ⟨hm.int.congr he,fun u hu => ?_⟩
  rw [shorten_eq ht ht' h hu,shorten_eq ht ht' h (left_mem_Icc.mpr ht'),
    ← integral_congr_ae (he.filter_mono (ae_mono (time_le hu.2)))]
  exact hm.eq u hu

theorem band_dis (ht : 0 ≤ T) (H : Cutoff ρ) (ν χ : ℝ) (hn : 0 < n)
    (hb : ∀ t, InBand n (X t)) (s : ℝ) :
    accum (dissipation ht ρ ν χ n (2*n) X) s = ν/4*gradTime ht X s + χ/4*fourthTime ht ρ X s := by
  unfold accum dissipation gradTime fourthTime
  erw [integral_add ((time_int ((gradAt_cont ρ n).comp (unfold_cont ht X)) s).const_mul _)
    ((time_int ((fourthAt_cont ρ (2*n)).comp (unfold_cont ht X)) s).const_mul _)]
  have he (t) : InBand n (unfoldPath ht X t) := hb _
  simp only [Function.comp_apply,(he _).gradient H hn le_rfl,
    (he _).fourth H (show 0 < 2*n by omega) (by omega),integral_const_mul,accum]

end Kawasaki.Energy

