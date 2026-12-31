import Kawasaki.SmoothApprox

/-! §2, lem:fourier-borel (ii) and (iii). The time space can be any compact
metric space, in particular the closed interval with its subspace topology. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} (h : Cutoff ρ) (s : ℝ)

def fixedMean (M : ℂ) := {v : Little h s | coeff h s v 0 = M}

theorem closed_fixedMean (M : ℂ) : IsClosed (fixedMean h s M) :=
  isClosed_eq (coeff_cont h s _) continuous_const

theorem fixedMean_embedding (M : ℂ) :
    MeasurableEmbedding (fun v : fixedMean h s M => coeff h s v) :=
  coordinate_on_subset (fun k => (coeff_cont h s k).measurable) (coeff_injective h s)
    (closed_fixedMean h s M).measurableSet

theorem fixedMean_sigma (M : ℂ) :
    MeasurableSpace.comap (fun v : fixedMean h s M => coeff h s v) inferInstance =
      borel (fixedMean h s M) := by
  rw [← BorelSpace.measurable_eq]
  exact (fixedMean_embedding h s M).comap_eq

variable {T D : Type*} [MetricSpace T] [CompactSpace T] {d : D → T}

def cutoffPath (U : T → Spectrum) (hU : ∀ k, Continuous (fun t => U t k)) (J : ℝ) :
    C(T,Little h s) := ⟨fun t => smoothApprox h s J (U t),
      (smooth_cont h s J).comp (continuous_pi hU)⟩

theorem cutoffPath_tendsto {U : T → Spectrum} (hU : ∀ k, Continuous (fun t => U t k))
    (v : C(T, Little h s)) (hv : ∀ t, coeff h s (v t) = U t) :
    Tendsto (cutoffPath h s U hU) atTop (𝓝 v) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (compact_smooth h (isCompact_range v.continuous)) ε hε] with J hJ
  intro t
  have ht := hJ (v t) (mem_range_self t)
  rw [hv] at ht
  exact ht

theorem path_fourier_iff (hd : DenseRange d) {U : T → Spectrum}
    (hU : ∀ k, Continuous (fun t => U t k)) :
    (∃ v : C(T,Little h s), ∀ t, coeff h s (v t) = U t) ↔
    CauchySeq (fun n : ℕ => cutoffPath h s U hU (2^n)) :=
  continuous_path_membership hd (coeff_cont h s) hU
    (fun j i => (smooth_weak h s (U (d j)) i).comp dyadic_top)
    (fun v hv => (cutoffPath_tendsto h s hU v hv).comp dyadic_top)

theorem path_fourier_test (hd : DenseRange d) {U : T → Spectrum}
    (hU : ∀ k, Continuous (fun t => U t k)) :
    (∃ v : C(T,Little h s), ∀ t, coeff h s (v t) = U t) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ j,
      dist (smoothApprox h s (2^m) (U (d j))) (smoothApprox h s (2^n) (U (d j))) ≤ ε :=
  (path_fourier_iff h s hd hU).trans (sampled_cauchy hd)

theorem path_fourier_sigma [Countable D] (hd : DenseRange d) :
    MeasurableSpace.comap (sampledCoords d (coeff h s)) inferInstance = borel C(T,Little h s) := by
  letI := borel C(T,Little h s)
  haveI : BorelSpace C(T,Little h s) := ⟨rfl⟩
  exact sampled_borel hd (coeff_cont h s) (coeff_injective h s)

theorem path_fourier_embedding [Countable D] [MeasurableSpace C(T,Little h s)]
    [BorelSpace C(T,Little h s)] (hd : DenseRange d) :
    MeasurableEmbedding (sampledCoords d (coeff h s)) :=
  coordinate_embedding (fun p => (sampled_cont d (coeff_cont h s) p).measurable)
    (sampled_inj hd (coeff_injective h s))

end Kawasaki
