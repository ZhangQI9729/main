import Kawasaki.LocalTrace
import Kawasaki.WindowNoise
import Kawasaki.Definition

/-! Solutions only on [0,T]. Outside this interval the field merely
stores a continuous extension. No equation or estimate there is used. -/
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

def WickOn (P : Measure W) (Y : FieldVersions H W) (D T : ℝ) (q : ℕ)
    (G : W × ℝ → Rough H) : Prop :=
  Measurable G ∧ (∀ᵐ w ∂P, MemLp (fun t => G (w,t)) 8 (timeLaw T)) ∧
    TendstoInMeasure P (fun J => asTimeLp (timeLaw T) 8
      (wickField H (-1) (-(1/8)) D q J ∘ Y.base)) atTop (asTimeLp (timeLaw T) 8 G)

structure WindowSolution (P : Measure W) (𝓕 : Filtration ℝ m)
    (Y : FieldVersions H W) (M a d ν A χ T : ℝ) (G L : W × ℝ → Rough H) : Prop where
  start : Measurable[𝓕 0] Y.initial
  mass : ∀ᵐ w ∂P, FixedMass (trace Y w) T M
  wick : χ ≠ 0 → WickOn P Y (wickScale a d ν) T 2 G ∧ WickOn P Y (wickScale a d ν) T 3 L
  identities : MartingaleIdentities P 𝓕 (Y.state zero_lt_one) (fun t w => L (w,t)) a d ν A χ T

omit [IsProbabilityMeasure P] in
theorem on_window (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L) (ht : 0 ≤ T) :
    WindowSolution P 𝓕 Y M a d ν A χ T G L where
  start := (coeff_embedding H _).measurable.comp (h.adapted 0 le_rfl)
  mass := h.mass.mono fun _ hw _ _ => hw _ (le_max_left _ _) _ rough_pos
  wick hc := ⟨⟨(h.wick hc).1.1,(h.wick hc).1.2 T ht⟩,(h.wick hc).2.1,(h.wick hc).2.2 T ht⟩
  identities := h.identities T ht

theorem WickOn.product {q : ℕ} (h : WickOn P Y D T q G) :
    TendstoInMeasure (P.prod (timeLaw T))
      (fun j => wickField H (-1) (-(1/8)) D q j ∘ Y.base) atTop G :=
  time_measure (fun _ => (wickField_cont _ _ _ _ _ _).measurable.comp (Y.joint _)) h.1
    (fun _ w => time_cont_lp
      ((wickField_cont _ _ _ _ _ _).comp (Y.state_cont zero_lt_one w)).continuousOn _) h.2.1 h.2.2

def Prepared (P : Measure W) (Y : FieldVersions H W) (G L : W × ℝ → Rough H)
    (T D χ : ℝ) (φ : ℕ → ℕ) :=
  χ ≠ 0 → ∀ᵐ w ∂P, Regular T D φ (trace Y w) (fun t => G (w,t)) (fun t => L (w,t))

omit [IsProbabilityMeasure P] in
theorem Prepared.extract (h : Prepared P Y G L T D χ φ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Prepared P Y G L T D χ (φ ∘ ψ) := by
  intro hc
  filter_upwards [h hc] with w hw
  refine ⟨hw.cont,hw.square,hw.cube,?_⟩
  filter_upwards [hw.point] with t ht
  exact ⟨ht.1.comp hψ.tendsto_atTop,ht.2.comp hψ.tendsto_atTop⟩

namespace WindowSolution
variable (h : WindowSolution P 𝓕 Y M a d ν A χ T G L)
    (h' : WindowSolution R 𝓖 Y' M a d ν A χ T G' L')
include h

theorem prepare (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Prepared P Y G L T (wickScale a d ν) χ (φ ∘ ψ) := by
  by_cases hc : χ = 0
  · exact ⟨id,strictMono_id,fun hn => (hn hc).elim⟩
  obtain ⟨hu,hv⟩ := h.wick hc
  obtain ⟨u,hu',h₁⟩ := (hu.product.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨v,hv',h₂⟩ := (hv.product.comp (hφ.comp hu').tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨u ∘ v,hu'.comp hv',fun _ => ?_⟩
  filter_upwards [hu.2.1,hv.2.1,Measure.ae_ae_of_ae_prod h₁,Measure.ae_ae_of_ae_prod h₂]
    with w hw hw' h₃ h₄
  refine ⟨trace_cont _ _,hw,hw',?_⟩
  filter_upwards [h₃,h₄] with t hr hr'
  rw [lower_trace]
  exact ⟨hr.comp hv'.tendsto_atTop,hr'⟩

include h' in
theorem common :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Prepared P Y G L T (wickScale a d ν) χ ψ ∧
      Prepared R Y' G' L' T (wickScale a d ν) χ ψ := by
  obtain ⟨ψ,hψ,he⟩ := h.prepare strictMono_id
  obtain ⟨θ,hθ,hf⟩ := h'.prepare hψ
  exact ⟨ψ ∘ θ,hψ.comp hθ,he.extract hθ,hf⟩

end WindowSolution

theorem obs_process (Y : FieldVersions H W) (L : W × ℝ → Rough H) (w : W)
    (ν A χ t : ℝ) (i : RealMode) :
    obs ν A χ i (trace Y w) (fun r => L (w,r)) t = processMP Y L ν A χ (probe i) t w := by
  simp only [obs,mode_trace,processMP,Probe.mp,fluctuation,Probe.drift]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  exact velocity_trace Y (fun _ => L (w,r)) w ν A χ r i

end Kawasaki.Comparison
