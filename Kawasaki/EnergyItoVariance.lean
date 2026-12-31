import Kawasaki.EnergyItoExponential

/-! Two differentiations at zero give centering and the Itô isometry without assuming a Gaussian law for random integrands. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S A : Ω → ℝ} {K t u x y : ℝ}


namespace NormalizedDensity
variable (g : NormalizedDensity P S A K)
include g

theorem first_zero (ht : t ∈ Ioo (-1:ℝ) 1) :
    (∫ w, densityFirst t (S w) (A w) ∂P) = 0 := by
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u w => itoDensity u (S w) (A w)) (F' := fun u w => densityFirst u (S w) (A w))
    (Ioo_mem_nhds ht.1 ht.2) (Eventually.of_forall fun u => (g.int u).aestronglyMeasurable)
    (g.int t) (g.first_meas t).aestronglyMeasurable
    (ae_of_all _ fun w u hu => densityFirst_bound
      (abs_le.mpr ⟨hu.1.le,hu.2.le⟩) (g.bound w).1 (S w))
    (g.exponential (by norm_num : (0:ℝ) ≤ 2))
    (ae_of_all _ fun w u _ => itoDensity_deriv _ _ _)
  have he := hh.2
  simp_rw [g.mass] at he
  exact he.unique (hasDerivAt_const _ _)

theorem second_zero :
    Integrable (fun w => S w ^ 2 - A w) P ∧ (∫ w, S w ^ 2 - A w ∂P) = 0 := by
  have hn : Ioo (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u w => densityFirst u (S w) (A w)) (F' := fun u w => densitySecond u (S w) (A w))
    hn (Eventually.of_forall fun u => (g.first_meas u).aestronglyMeasurable)
    (g.first_int (by norm_num)) (g.second_meas 0).aestronglyMeasurable
    (ae_of_all _ fun w u hu => densitySecond_bound
      (abs_le.mpr ⟨hu.1.le,hu.2.le⟩) (g.bound w).1 (S w))
    ((g.exponential (by norm_num : (0:ℝ) ≤ 3)).const_mul 2)
    (ae_of_all _ fun w u _ => densityFirst_deriv _ _ _)
  have he : (∫ w, densitySecond 0 (S w) (A w) ∂P) = 0 :=
    hh.2.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      ((eventually_mem_set.mpr hn).mono fun _ hu => g.first_zero hu))
  simpa [densitySecond,itoDensity] using And.intro hh.1 he

theorem isometry [IsFiniteMeasure P] :
    MemLp S 2 P ∧ (∫ w, S w ^ 2 ∂P) = ∫ w, A w ∂P := by
  have ha : Integrable A P := (integrable_const K).mono' g.ma.aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (g.bound w).1]
      exact (g.bound w).2)
  obtain ⟨hi,he⟩ := g.second_zero
  have hs : Integrable (fun w => S w ^ 2) P := by
    simpa only [Pi.add_def,sub_add_cancel] using hi.add ha
  rw [integral_sub hs ha,sub_eq_zero] at he
  exact ⟨(memLp_two_iff_integrable_sq g.ms.aestronglyMeasurable).mpr hs,he⟩

end NormalizedDensity

end Kawasaki.Energy

