import Kawasaki.EnergyMildReduction
import Kawasaki.EnergyInputLaw

/-! The observed noise, initial state and the prescribed space-time Wick versions on the original sample space. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}

variable {ht : 0 ≤ T} {w : Noise T} {X Y Z : Trajectory T} {p : Phase} {q : Frequency}
  {b : ℝ} {U F L : ℝ → ℝ}
variable {W : Fin 3 → Paths H T} {δ : ℝ} {ψ : ℕ → ℕ}
open Wick
variable {κ : ℝ} {R : Fin 3 → C(Window T,Little H (-κ))} {ξ : C(Window T,Spectrum)}
open Convolution
open ProbabilityTheory JumpSystem
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ mΩ} {S : FieldVersions H Ω} {J₂ J₃ : Ω × ℝ → Rough H}
  {N₀ : RealMode → ℝ → Ω → ℝ}

theorem sample_refine (h : WindowSolution P 𝓕 S M a d ν A χ T J₂ J₃)
    (ht : 0 ≤ T) (hc : 0 < χ) (hφ : StrictMono φ)
    (hb : DiagonalBracket P 𝓕 T N₀ (fun i => 1/(a*d^2)*rate i))
    (hd : DrivenBy P S J₃ ν A χ T N₀) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ z ∂P,
      Tracks ht M (wickScale a d ν) ν A χ (φ ∘ ψ) (state (S.initial z)) (noisePath ht N₀ z)
        (viewPath (sample T S z)) (extend ht (sample T S z)) (fun t => J₃ (z,t)) ∧
      Regular T (wickScale a d ν) (φ ∘ ψ) (extend ht (sample T S z))
        (fun t => J₂ (z,t)) (fun t => J₃ (z,t)) := by
  obtain ⟨ψ,hψ,he,hr⟩ := ready_extract h hφ
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [he hc.ne',hr,hd,noisePath_eval ht hb] with z hp hz hd' hb'
  rw [cubeChoice,if_neg hc.ne'] at hz
  have eq : ∀ t ∈ Icc 0 T, extend ht (sample T S z) t = trace S z t :=
    fun _ ht' => sample_on ht S z ht'
  refine ⟨⟨hz.congr eq (extend_cont _ _) EventuallyEq.rfl,fun _ => rfl,?_,?_⟩,
    ⟨extend_cont _ _,hp.square,hp.cube,?_⟩⟩
  · change loc (sample T S z ⟨0,le_rfl,ht⟩) = _
    rw [← at_window ht]
    change loc (extend ht (sample T S z) 0) = _
    rw [eq _ (left_mem_Icc.mpr ht)]
    exact congrArg state (trace_coeff _ _ le_rfl zero_lt_one)
  · intro i s
    rw [hb',hd' i _ s.property,← obs_process,obs,obs,eq _ s.property,eq _ (left_mem_Icc.mpr ht)]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr'
    rw [uIcc_of_le s.property.1] at hr'
    simp only [eq _ (Icc_subset_Icc_right s.property.2 hr')]
  filter_upwards [hp.point,ae_restrict_mem measurableSet_Ioc] with r hr' hm
  rwa [eq _ (Ioc_subset_Icc_self hm)]

end Kawasaki.Energy

