import Kawasaki.RadiusCauchy
import Kawasaki.PowerTimeTransfer

/-! Real radii give the same Wick versions in every finite moment, including after a square-integrable tilt. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {D M s a d ν A χ p T : ℝ} {m : ℕ}
    {W : Type} [MeasurableSpace W] {P Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ γ : Measure (Little H (-1))} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {Y : FieldVersions H W} {U V : WickMap H} {F : Little H (-1) → Little H (-s)}
    {r : ℕ → ℝ} {Φ : ProbabilityMeasure Spectrum}

def radiusCut (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) (x : Little H (-1)) :=
  powerAt H (-s) D m b R (Kawasaki.coeff H _ x)

theorem radius_meas (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) :
    Measurable (radiusCut H s D m b R) :=
  (powerAt_cont _ _ _ _ _ _).measurable.comp (coeff_embedding _ _).measurable

def RadiusLimits (μ : Measure (Little H (-1))) (D : ℝ) (m : ℕ)
    (F : Little H (-1) → Little H (-s)) :=
  (∀ b R, AllLp μ (radiusCut H s D m b R)) ∧
  ∀ b r, unitRadii r → MomentLimit μ (fun i => radiusCut H s D m b (r i)) F

theorem radius_gaussian (hr : MeasurePreserving (Kawasaki.coeff H (-1)) γ (reference M D))
    (hD : 0 < D) (hm : m ≤ 4) (hs : 0 < s) (hf : WickVersion γ D m F) :
    RadiusLimits γ D m F := by
  have hl (b R) : AllLp γ (radiusCut H s D m b R) :=
    fun p hp => (powerAt_lp (free_coordinate M D) H (-s) D m b R p hp).comp_measurePreserving hr
  refine ⟨hl,fun b r hu => ?_⟩
  let G := radiusPair H (-s) D m b r
  have hg (c i) : Measurable (G c i) := by
    cases c
    · exact (power_cont H (-s) D m false i).measurable
    · exact (powerAt_cont H (-s) D m b (r i)).measurable
  have ht := (radius_cauchy H M hD b hu hs hm).comp hr hg
  refine ht.transfer (fun c i => (hg c i).comp hr.measurable) ?_ hf.meas ?_ true
  · intro c i
    cases c
    · exact cutoff_lp hr s m false i
    · exact hl _ _
  · have he : (fun i x => G false i (Kawasaki.coeff H (-1) x)) =
        wickField H (-1) (-s) D m :=
      funext fun i => funext fun x => smooth_power H _ _ _ _ i x
    change TendstoInMeasure γ (fun i x => G false i (Kawasaki.coeff H (-1) x)) atTop F
    rw [he]
    exact hf.prob

theorem RadiusLimits.transfer (h : RadiusLimits γ D m F) (hf : WickVersion γ D m F)
    (hd : SquareDensity γ μ) : RadiusLimits μ D m F :=
  ⟨fun b R => hd.moments (h.1 b R),fun b r hr =>
    hd.limit (fun i => h.1 b (r i)) hf.moments (h.2 b r hr)⟩

end Kawasaki.Wick

