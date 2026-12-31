import Kawasaki.BlockPeak

/-! Countable union estimate and the contribution of one frequency
level to the high-frequency probability. -/
open MeasureTheory Filter Finset Real
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem countable_union_bound {I : Type} [Countable I] {B : Set Ω} (A : I → Set Ω)
    {C : I → ℝ} (hs : Summable C) (he : ∀ w ∈ B, ∃ i, w ∈ A i)
    (hp : ∀ i, μ.real (A i) ≤ C i) :
    μ.real B ≤ ∑' i, C i := by
  have hn (i : I) := measureReal_nonneg.trans (hp i)
  have hu : μ B ≤ ENNReal.ofReal (∑' i, C i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
    refine (measure_mono (t := ⋃ i, A i) fun w hw => Set.mem_iUnion.mpr (he w hw)).trans
      ((measure_iUnion_le A).trans (ENNReal.tsum_le_tsum fun i => ?_))
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (hp i)
  simpa only [ENNReal.toReal_ofReal (tsum_nonneg hn)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hu

def highEvent {Ω : Type} (ρ : Plane → ℝ) (s : ℝ) (Y : ℝ → Ω → Spectrum) (T r : ℝ) (J : ℕ) :=
  {w | ∃ j ≥ J, ∃ t ∈ Set.Icc 0 T, r < blockSize ρ (-s) (Y t w) j}

variable {ρ : Plane → ℝ} {s T r : ℝ} {J : ℕ} {Y : ℝ → Ω → Spectrum}

theorem highEvent_bound {C : ℕ → ℝ} (hs : Summable C)
    (he : ∀ j, μ.real {w | ∃ t ∈ Set.Icc 0 T, r < blockSize ρ (-s) (Y t w) j} ≤ C j) :
    μ.real (highEvent ρ s Y T r J) ≤ ∑' i, C (i+J) := by
  refine countable_union_bound _ ((summable_nat_add_iff J).mpr hs) ?_ (fun i => he (i+J))
  rintro w ⟨j,hj,t,ht,he'⟩
  exact ⟨j-J,t,ht,by rwa [Nat.sub_add_cancel hj]⟩

namespace Equilibrium
variable {N : ℕ} {K : Kac (Grid N)} {β : ℝ} {m : ℤ} {a b d p C : ℝ} {ha : 0 < a}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → Config (Grid N)}
    (h : Equilibrium K β m ha b μ X)
include h

omit [IsFiniteMeasure μ] in
theorem block_event (H : Cutoff ρ) (hT : 0 ≤ T) (hr : 0 < r) (hp : 0 ≤ p) (j : ℕ)
    (hb : (∫ w, peak (fun t w => ‖K.blockValue d b ρ j (X t w)‖) 0 T w ^ p ∂μ) ≤ C) :
    μ.real {w | ∃ t ∈ Set.Icc 0 T, r < blockSize ρ (-s)
      (coeff H (-s) (extendField H (-s) (K.gridX d b (X t w)))) j} ≤
      (dyadicWeight (-s) j)^p*C/r^p := by
  let f (σ : Config (Grid N)) := ‖K.blockValue d b ρ j σ‖
  let P := peak (fun t w => f (X t w)) 0 T
  have hh := h.chain.eval_regular f 0 T
  have hw := weight_pos (-s) j
  have he (w : Ω) : (dyadicWeight (-s) j * P w)^p = (dyadicWeight (-s) j)^p * P w^p :=
    mul_rpow hw.le (hh.nonneg hT w)
  have hi : Integrable (fun w => (dyadicWeight (-s) j * P w)^p) μ := by
    simp only [he]
    exact (h.chain.eval_peak_int f hT hp).const_mul _
  have hu : (∫ w, (dyadicWeight (-s) j * P w)^p ∂μ) ≤ dyadicWeight (-s) j ^ p * C := by
    simp only [he,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (markov_power hr hp
    (fun w => mul_nonneg hw.le (hh.nonneg hT w)) hi hu)
  rintro w ⟨t,ht,ht'⟩
  rw [blockSize,extendField_fourier] at ht'
  exact ht'.le.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hh.le_peak ht w)) hw.le)

end Equilibrium
end Kawasaki
