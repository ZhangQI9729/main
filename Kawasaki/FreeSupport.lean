import Kawasaki.FreeCauchy
import Kawasaki.JointMoments
import Kawasaki.SharedWick

/-! Gaussian support and exact realization as a law on each little
space. The inverse coefficient map is needed only almost surely. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {s a M D : ℝ} {m : ℕ}

structure ReferenceVersion (H : Cutoff ρ) (s M D : ℝ) (Y : Spectrum → Little H (-s)) : Prop where
  meas : Measurable Y
  moments : AllLp (reference M D) Y
  agrees : ∀ᵐ x ∂reference M D, Kawasaki.coeff H (-s) (Y x) = x

theorem realize_reference (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) (hs : 0 < s) :
    ∃ Y, ReferenceVersion H s M D Y := by
  let G := Chaos.power H (-s) D 1 false
  have hc : MomentCauchy (reference M D) G :=
    (power_cauchy H M hD hs (by norm_num : 1 ≤ 4)).fixed false
  have hm : ∀ n, Measurable (G n) := fun n => (power_cont _ _ _ _ _ _).measurable
  have hi : ∀ n, AllLp (reference M D) (G n) := power_lp _ _ _ _ _ _
  obtain ⟨Y,hy,u,hu,hl⟩ := borel_versions (fun _ : Unit => reference M D)
    _ hm (fun _ => hc.probability hi)
  refine ⟨Y,hy,(hc.limit hm hi hy hu (hl ()).1).1,?_⟩
  filter_upwards [(hl ()).1] with x hx
  exact tendsto_nhds_unique (((continuous_pi (coeff_cont H (-s))).tendsto (Y x)).comp hx)
    ((first_limit H (-s) D false x).comp hu.tendsto_atTop)

theorem support (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) :
    ∀ᵐ x ∂reference M D, x ∈ allNegative H := by
  have he (n : ℕ) : ∀ᵐ x ∂reference M D,
      x ∈ Set.range (Kawasaki.coeff H (-(1/((n:ℝ)+1)))) := by
    obtain ⟨Y,hY⟩ := realize_reference H M hD (by positivity : 0 < 1/((n:ℝ)+1))
    exact hY.agrees.mono fun x hx => ⟨Y x,hx⟩
  exact (ae_all_iff.mpr he).mono fun x hx => Set.mem_iInter.mpr hx

theorem reference_full (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) :
    reference M D (allNegative H) = 1 :=
  (prob_compl_eq_zero_iff (allNegative_meas H)).mp (support H M hD)

theorem little_reference (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) (hs : 0 < s) :
    ∃ μ : ProbabilityMeasure (Little H (-s)), AllLp μ.toMeasure id ∧
      MeasurePreserving (Kawasaki.coeff H (-s)) μ.toMeasure (reference M D) := by
  obtain ⟨Y,hY⟩ := realize_reference H M hD hs
  refine ⟨⟨(reference M D).map Y,Measure.isProbabilityMeasure_map hY.meas.aemeasurable⟩,
    fun p hp => (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      hY.meas.aemeasurable).mpr (hY.moments p hp),⟨(coeff_embedding _ _).measurable,?_⟩⟩
  erw [Measure.map_map (coeff_embedding _ _).measurable hY.meas]
  exact (Measure.map_congr hY.agrees).trans Measure.map_id

end Kawasaki.Wick
