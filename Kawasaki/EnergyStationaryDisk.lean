import Kawasaki.EnergyDiskFirstPower
import Kawasaki.EnergyInputLaw

/-! One deterministic subsequence for the critical sharp powers and the comparison at stationary initial points. -/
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

variable [IsProbabilityMeasure P]

theorem stationary_sharp_sequence (h : StationarySolution P Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ) (T : ℝ) (hφ : StrictMono φ) :
    ∃ (F : WickMap H) (ψ : ℕ → ℕ), StrictMono ψ ∧
      ∀ᵐ ω ∂P, SharpLimit T (wickScale a d ν) 1 16 Y F (φ ∘ ψ) ω ∧
      SharpLimit T (wickScale a d ν) 2 8 Y U (φ ∘ ψ) ω ∧
      SharpLimit T (wickScale a d ν) 3 8 Y V (φ ∘ ψ) ω ∧
      MemLp (fun t => V (Y.base (ω,t))) 8 (timeLaw T) := by
  obtain ⟨F,hF⟩ := first_sharp_time h ha hd hν hc
  obtain ⟨_,hu,hv⟩ := Wick.stationary_transfer h ha hd hν hc (Measure.AbsolutelyContinuous.refl P)
  obtain ⟨α,hα,h₁⟩ := sharp_refine hF T 16 (by norm_num) hφ
  obtain ⟨β,hβ,h₂⟩ := sharp_refine hu T 8 (by norm_num) (hφ.comp hα)
  obtain ⟨γ,hγ,h₃⟩ := sharp_refine hv T 8 (by norm_num) (hφ.comp (hα.comp hβ))
  refine ⟨F,_,(hα.comp hβ).comp hγ,?_⟩
  filter_upwards [h₁,h₂,h₃,(hv T 8 (by norm_num)).1] with w ha' hb' hc' hl
  exact ⟨ha'.refine (hβ.comp hγ).tendsto_atTop,hb'.refine hγ.tendsto_atTop,hc',hl⟩

theorem stationary_disk_control (h : StationarySolution P Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ) (ht : 0 ≤ T)
    (he : Prepared P Y (U ∘ Y.base) (V ∘ Y.base) T (wickScale a d ν) χ φ) (C : ℝ)
    {δ : ℕ → ℕ} (hδ : StrictMono δ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ w ∂P,
      DiskControl ht C (wickScale a d ν) M ν A χ (δ ∘ ψ) (viewPath (sample T Y w))
        (selectedCube ht (wickScale a d ν) χ φ (sample T Y w)) := by
  obtain ⟨_,ψ,hψ,hh⟩ := stationary_sharp_sequence h ha hd hν hc T hδ
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hh,trace_mass h.toFieldSolution T,he hc.ne'] with w hw hm he'
  refine sample_control ht hm (hδ.comp hψ).tendsto_atTop hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 ?_ _ _ _ _
  rw [selectedCube,if_neg hc.ne']
  exact (realize ht he' (fun _ hr => sample_on ht Y w hr)).2

end Kawasaki.Energy

