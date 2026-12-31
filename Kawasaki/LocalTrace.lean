import Kawasaki.TraceObservation

/-! The linear branch does not require the existence of any Wick power.
Read back the continuous path from the same observations in both cases. -/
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

theorem linear_velocity (ν A : ℝ) (i : RealMode) (p q : Rough H) :
    velocity ν A 0 i p q = -OU.damping ν A i * mode i p := by
  rw [velocity,read_body,OU.damping]
  ring

theorem linear_obs_cont (ht : 0 ≤ T) (hx : Continuous x) (ν A : ℝ) (i : RealMode) :
    ContinuousOn (obs ν A 0 i x v) (Icc 0 T) := by
  apply ContinuousOn.sub (((mode_cont H i).comp hx).continuousOn.sub continuousOn_const)
  simp only [linear_velocity]
  rw [← uIcc_of_le ht]
  exact intervalIntegral.continuousOn_primitive_interval'
    ((continuous_const.mul ((mode_cont H i).comp hx)).intervalIntegrable _ _) (by simp)

theorem linear_match (ht : 0 ≤ T) (hx : Continuous x) (hy : Continuous y)
    (hm : FixedMass x T M) (hm' : FixedMass y T M)
    (hz : DenseRange z) (h₀ : x 0 = y 0)
    (he : ∀ i j, obs ν A 0 i x v (z j) = obs ν A 0 i y v' (z j)) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  intro t ht'
  have hread (i : RealMode) : mode i (x t) = mode i (y t) := by
    have hh := hz.equalizer
      (continuousOn_iff_continuous_restrict.mp (linear_obs_cont (v := v) ht hx ν A i))
      (continuousOn_iff_continuous_restrict.mp (linear_obs_cont (v := v') ht hy ν A i))
      (funext (he i))
    let f (r) := -OU.damping ν A i * mode i (x r)
    let g (r) := -OU.damping ν A i * mode i (y r)
    have hf : Continuous f := continuous_const.mul ((mode_cont H i).comp hx)
    have hg : Continuous g := continuous_const.mul ((mode_cont H i).comp hy)
    have hv := variation (a := 0) (F := fun _ => 0) (b := OU.damping ν A i)
      (X := fun r => mode i (x r) - mode i (y r)) ht'.1
      ((hf.sub hg).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (fun r hr => by
        have h₁ : obs ν A 0 i x v r = obs ν A 0 i y v' r :=
          congrFun hh ⟨r,Icc_subset_Icc_right ht'.2 hr⟩
        simp only [obs,linear_velocity,h₀] at h₁
        rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
        unfold f g
        linarith)
      (fun r => by simp only [f,g]; ring)
    simpa only [neg_zero,zero_mul,sub_eq_zero] using hv
  have h₁ := hm t ht'
  have h₂ := hm' t ht'
  apply coeff_injective H _
  exact (assemble_read h₁.2).symm.trans ((congrArg₂ assemble (h₁.1.trans h₂.1.symm)
    (funext hread)).trans (assemble_read h₂.2))

def compatible (ht : 0 ≤ T) (H : Cutoff ρ) (M D χ : ℝ) (φ : ℕ → ℕ) : Set (Paths H T) :=
  {x | FixedMass (extend ht x) T M ∧ (χ ≠ 0 → x ∈ valid ht H M D φ)}

variable (ht : 0 ≤ T)

theorem compatible_inj (hν : 0 < ν) (hφ : StrictMono φ) (hz : DenseRange z) :
    InjOn (observations ht H D ν A χ φ z) (compatible ht H M D χ φ) := by
  intro x hx y hy he
  by_cases hc : χ = 0
  · subst χ
    have hh := linear_match (v := values ht D φ 3 x) (v' := values ht D φ 3 y)
      (ν := ν) (A := A) ht (extend_cont ht x) (extend_cont ht y) hx.1 hy.1 hz
      (coeff_injective H _ (congrArg Prod.fst he))
      (fun i j => congrFun (congrFun (congrArg Prod.snd he) i) j)
    apply ContinuousMap.ext
    intro t
    rw [← at_window ht x,← at_window ht y]
    exact hh _ t.property
  exact observation_injective ht hν hφ hz (hx.2 hc) (hy.2 hc) he

variable [MeasurableSpace (Paths H T)] [BorelSpace (Paths H T)]

theorem compatible_meas (M D χ : ℝ) (φ : ℕ → ℕ) :
    MeasurableSet (compatible ht H M D χ φ) := by
  by_cases hc : χ = 0
  · simpa only [compatible,hc,ne_eq,not_true_eq_false,false_implies,and_true] using
      (mass_closed ht H M).measurableSet
  simpa only [compatible,ne_eq,hc,not_false_eq_true,true_implies,setOf_and] using
    ((mass_closed ht H M).measurableSet.inter (valid_meas ht M D φ))

end Kawasaki.Comparison
