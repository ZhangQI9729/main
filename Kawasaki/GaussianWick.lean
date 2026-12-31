import Kawasaki.FreeSupport

/-! §2, l:gaussian-wick and §7, l:gaussian-support. A single Borel
version on Little H (-1) works for all target regularities, both
cutoff families and all finite exponents. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {s a M D : ℝ} {m : ℕ}

def TwoCutoffs (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (J : ℕ)
    (x : Little H (-1)) := Chaos.power H (-s) D m b J (Kawasaki.coeff H (-1) x)

def GaussianWick (μ : Measure (Little H (-1))) (D : ℝ) (m : ℕ)
    (U : Little H (-1) → Spectrum) :=
  Measurable U ∧ ∀ s : ℝ, 0 < s → ∃ W : Little H (-1) → Little H (-s),
    WickVersion μ D m W ∧ (∀ x, Kawasaki.coeff H (-s) (W x) = U x) ∧
      ∀ b : Bool, MomentLimit μ (TwoCutoffs H s D m b) W

theorem cutoff_meas (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (J : ℕ) :
    Measurable (TwoCutoffs H s D m b J) :=
  (power_cont _ _ _ _ _ _).measurable.comp (coeff_embedding _ _).measurable

variable {μ : Measure (Little H (-1))} [IsProbabilityMeasure μ]
    (hr : MeasurePreserving (Kawasaki.coeff H (-1)) μ (reference M D))
include hr

omit [IsProbabilityMeasure μ] in
theorem cutoff_lp (s : ℝ) (m : ℕ) (b : Bool) (J : ℕ) :
    AllLp μ (TwoCutoffs H s D m b J) :=
  fun p hp => (power_lp _ _ _ _ _ _ _ p hp).comp_measurePreserving hr

omit [IsProbabilityMeasure μ] in
theorem cutoff_cauchy (hD : 0 < D) (hs : 0 < s) (hm : m ≤ 4) :
    JointCauchy μ (TwoCutoffs H s D m) :=
  (power_cauchy H M hD hs hm).comp hr fun _ _ => (power_cont _ _ _ _ _ _).measurable

theorem gaussian_versions (hμ : AllLp μ id) (hD : 0 < D) (hm : m ≤ 4) :
    ∃ U, GaussianWick μ D m U := by
  have he (a : ℝ) : TwoCutoffs H a D m false = wickField H (-1) (-a) D m :=
    funext fun J => funext fun x => smooth_power H _ _ _ _ J x
  obtain ⟨U,hU⟩ := shared_wick (h := H) (D := D) (r := m) hμ
    (fun a ha => he a ▸ (cutoff_cauchy hr hD ha hm).fixed false)
  refine ⟨U,hU.1,fun a ha => ?_⟩
  obtain ⟨W,hW,hw⟩ := hU.2 a ha
  refine ⟨W,hW,hw,?_⟩
  apply (cutoff_cauchy hr hD ha hm).transfer (cutoff_meas _ _ _ _) (cutoff_lp hr _ _) hW.meas
  rw [he]
  exact hW.prob

omit hr [IsProbabilityMeasure μ] in
theorem gaussian_wick (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) :
    reference M D (allNegative H) = 1 ∧
    ∃ μ : ProbabilityMeasure (Little H (-1)), AllLp μ.toMeasure id ∧
      MeasurePreserving (Kawasaki.coeff H (-1)) μ.toMeasure (reference M D) ∧
      ∀ m ≤ 4, ∃ U, GaussianWick μ.toMeasure D m U := by
  obtain ⟨μ,hμ,hc⟩ := little_reference H M hD zero_lt_one
  exact ⟨reference_full H M hD,μ,hμ,hc,fun _ hm => gaussian_versions hc hμ hD hm⟩

end Kawasaki.Wick
