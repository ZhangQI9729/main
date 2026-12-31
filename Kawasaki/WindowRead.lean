import Kawasaki.WindowSolution

/-! In each branch read the driving coordinates on the entire window
from a common Borel map of the observed path. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Comparison
open RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ D T M a d : ℝ} {φ : ℕ → ℕ}
    {z : ℕ → Window T} {x y u v u' v' : ℝ → Rough H}
    {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {R : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {𝓕 : Filtration ℝ m} {𝓖 : Filtration ℝ m'} {Y : FieldVersions H W} {Y' : FieldVersions H W'}
    {G L : W × ℝ → Rough H} {G' L' : W' × ℝ → Rough H}

def DrivenBy (P : Measure W) (Y : FieldVersions H W) (L : W × ℝ → Rough H)
    (ν A χ T : ℝ) (B : RealMode → ℝ → W → ℝ) :=
  ∀ᵐ w ∂P, ∀ i t, t ∈ Icc 0 T → B i t w = processMP Y L ν A χ (probe i) t w

def readWindow (ht : 0 ≤ T) (H : Cutoff ρ) (D ν A χ : ℝ) (φ : ℕ → ℕ)
    (x : Paths H T) (i : RealMode) (t : Window T) :=
  obs ν A χ i (extend ht x) (values ht D φ 3 x) t

theorem readWindow_meas (ht : 0 ≤ T) [MeasurableSpace (Paths H T)] [BorelSpace (Paths H T)]
    (D ν A χ : ℝ) (φ : ℕ → ℕ) : Measurable (readWindow ht H D ν A χ φ) := by
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun t =>
    (measurable_pi_apply 0).comp ((measurable_pi_apply i).comp
      (measurable_snd.comp (observation_meas ht _ _ _ _ _ (fun _ => t))))

namespace WindowSolution
variable {B : RealMode → ℝ → W → ℝ} {B' : RealMode → ℝ → W' → ℝ}
    (h : WindowSolution P 𝓕 Y M a d ν A χ T G L)
    (h' : WindowSolution R 𝓖 Y' M a d ν A χ T G' L')
    (ht : 0 ≤ T)

include h
omit [IsProbabilityMeasure P] in
theorem drivers :
    ∃ B, DiagonalBracket P 𝓕 T B (fun i => 1/(a*d^2)*rate i) ∧ DrivenBy P Y L ν A χ T B := by
  obtain ⟨N,hN,hb⟩ := h.identities
  exact ⟨N ∘ probe,DiagonalBracket.of_brackets hb,ae_all_iff.mpr fun i => hN (probe i)⟩

omit [IsProbabilityMeasure P] in
theorem full (he : Prepared P Y G L T (wickScale a d ν) χ φ) :
    ∀ᵐ w ∂P, sample T Y w ∈ compatible ht H M (wickScale a d ν) χ φ := by
  by_cases hc : χ = 0
  · filter_upwards [h.mass] with w hw
    refine ⟨fun r hr => ?_,fun hne => (hne hc).elim⟩
    rw [sample_on ht _ _ hr]; exact hw r hr
  filter_upwards [h.mass,he hc] with w hm hw
  have hu := mem_valid (x := sample T Y w) ht hw hm (fun _ hr => sample_on ht _ _ hr)
  exact ⟨hu.1,fun _ => hu⟩

omit h [IsProbabilityMeasure P] in
theorem reads (he : Prepared P Y G L T (wickScale a d ν) χ φ) :
    ∀ᵐ w ∂P, ∀ i (t : Window T), readWindow ht H (wickScale a d ν) ν A χ φ (sample T Y w) i t =
      processMP Y L ν A χ (probe i) t w := by
  by_cases hc : χ = 0
  · subst χ
    refine ae_of_all _ fun w i t => ?_
    rw [← obs_process,readWindow,obs,obs,sample_on ht _ _ t.property,
      sample_on ht _ _ (left_mem_Icc.mpr ht)]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.property.1] at hr
    simp only [linear_velocity,sample_on ht _ _ (Icc_subset_Icc_right t.property.2 hr)]
  filter_upwards [he hc] with w hw i t
  rw [readWindow,obs_on ht hw (fun _ hr => sample_on ht _ _ hr) ν A χ i t.property,obs_process]

omit h [IsProbabilityMeasure P] in
theorem observed (he : Prepared P Y G L T (wickScale a d ν) χ φ) (z : ℕ → Window T) :
    ∀ᵐ w ∂P, observations ht H (wickScale a d ν) ν A χ φ z (sample T Y w) =
      (Y.initial w,fun i j => processMP Y L ν A χ (probe i) (z j) w) := by
  filter_upwards [reads ht he] with w hw
  refine Prod.ext ?_ (funext fun i => funext fun j => hw i (z j))
  change coeff H roughOrder (extend ht (sample T Y w) 0) = Y.initial w
  rw [sample_on ht _ _ (left_mem_Icc.mpr ht),trace_coeff _ _ le_rfl zero_lt_one]
  rfl

end WindowSolution
end Kawasaki.Comparison
