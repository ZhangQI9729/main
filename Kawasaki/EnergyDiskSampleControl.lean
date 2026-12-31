import Kawasaki.EnergyDiskSamples

/-! Time convergence of the three sharp powers implies the pathwise Galerkin comparison hypotheses. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}
variable {ht : 0 ≤ T} {m n l : ℕ} {F : WickMap H} {ψ : ℕ → ℕ} {ω : W}
  {B : RealMode → ℝ → W → ℝ} {Q : ℝ → Rough H} {X : Trajectory T}
attribute [local instance] factSixteen factEight

theorem SharpLimit.moment {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : SharpLimit T D m p Y F φ ω)
    (ht : 0 ≤ T) (hm : FixedMass (trace Y ω) T M) (hp : p ≠ ∞) (he : p.toReal = l) :
    ∃ K, Tendsto (fun j => diskMoment ht H D M m l (φ j) (viewPath (sample T Y ω)))
      atTop (𝓝 K) := by
  obtain ⟨K,hK⟩ := time_moment_tendsto hp he (fun j => sample_mem ht hm D m (φ j) p) h
  refine ⟨K,hK.congr fun j => integral_congr_ae ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hs
  rw [sample_block ht hm D m (φ j) (Ioc_subset_Icc_self hs)]

theorem SharpLimit.error (h : SharpLimit T D 3 8 Y V φ ω)
    (ht : 0 ≤ T) (hm : FixedMass (trace Y ω) T M) (hφ : Tendsto φ atTop atTop)
    (hv : MemLp (fun t => V (Y.base (ω,t))) 8 (timeLaw T))
    (he : Q =ᵐ[timeLaw T] fun t => V (Y.base (ω,t))) :
    Tendsto (fun j => diskDefect ht D M (φ j) (viewPath (sample T Y ω)) Q) atTop (𝓝 0) := by
  have hh := time_cube_tendsto (V := V ∘ Y.base) (fun j => sample_mem ht hm D 3 (φ j) 8) hv h
  refine diskDefect_limit ht hφ (hv.ae_eq he.symm) (hh.congr fun j => integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,he] with t hs hq
  rw [sample_block ht hm D 3 (φ j) (Ioc_subset_Icc_self hs),hq]
  rfl

theorem sample_control (ht : 0 ≤ T) (hm : FixedMass (trace Y ω) T M)
    (hφ : Tendsto φ atTop atTop) (h₁ : SharpLimit T D 1 16 Y F φ ω)
    (h₂ : SharpLimit T D 2 8 Y U φ ω) (h₃ : SharpLimit T D 3 8 Y V φ ω)
    (hv : MemLp (fun t => V (Y.base (ω,t))) 8 (timeLaw T))
    (he : Q =ᵐ[timeLaw T] fun t => V (Y.base (ω,t))) (C ν A χ : ℝ) :
    DiskControl ht C D M ν A χ φ (viewPath (sample T Y ω)) Q := by
  obtain ⟨_,ha⟩ := h₁.moment ht hm (by norm_num) (l := 16) (by norm_num)
  obtain ⟨_,hb⟩ := h₂.moment ht hm (by norm_num) (l := 8) (by norm_num)
  exact ⟨diskBudget_bounded ht H C D M ν A χ ha hb,h₃.error ht hm hφ hv he⟩

end Kawasaki.Energy

