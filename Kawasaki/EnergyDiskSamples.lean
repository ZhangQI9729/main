import Kawasaki.EnergyDiskTimeNorm

/-! Agreement between stationary field cutoffs and cutoffs of the reconstructed phase-space path. -/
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

def sharpSample (D : ℝ) (m n : ℕ) (Y : FieldVersions H W) :=
  Wick.radiusCut H (1/8) D m true n ∘ Y.base

theorem sample_block (ht : 0 ≤ T) (h : FixedMass (trace Y ω) T M)
    (D : ℝ) (m n : ℕ) {t : ℝ} (hs : t ∈ Icc 0 T) :
    diskBlock H D M m n (unfoldPath ht (viewPath (sample T Y ω)) t) =
      sharpSample D m n Y (ω,t) := by
  have hv : unfoldPath ht (viewPath (sample T Y ω)) t = loc (trace Y ω t) :=
    congrArg loc (sample_on ht Y ω hs)
  have hh : RealAt M (trace Y ω t) := h t hs
  rw [hv,diskBlock,loc_spec hh,sharpSample,Function.comp_apply,Wick.radiusCut,
    Chaos.powerAt_nat,← lower_trace,lower_coeff]
  rfl

theorem sample_mem (ht : 0 ≤ T) (h : FixedMass (trace Y ω) T M)
    (D : ℝ) (m n : ℕ) (p : ℝ≥0∞) :
    MemLp (fun t => sharpSample D m n Y (ω,t)) p (timeLaw T) := by
  let f := fun t => diskBlock H D M m n (unfoldPath ht (viewPath (sample T Y ω)) t)
  have hc : Continuous f := (diskBlock_cont H D M m n).comp (unfold_cont ht _)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0:ℝ) T))
  have hf : MemLp f p (timeLaw T) := MemLp.of_bound hc.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioc).mono fun t hs => hC t (Ioc_subset_Icc_self hs))
  refine hf.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hs
  exact sample_block ht h D m n (Ioc_subset_Icc_self hs)

def SharpLimit (T D : ℝ) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Y : FieldVersions H W) (F : WickMap H)
    (φ : ℕ → ℕ) (ω : W) :=
  Tendsto (fun j => asTimeLp (timeLaw T) p (sharpSample D m (φ j) Y) ω) atTop
    (𝓝 (asTimeLp (timeLaw T) p (F ∘ Y.base) ω))

theorem SharpLimit.refine {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : SharpLimit T D m p Y F φ ω)
    (hψ : Tendsto ψ atTop atTop) : SharpLimit T D m p Y F (φ ∘ ψ) ω :=
  Tendsto.comp h hψ

end Kawasaki.Energy

