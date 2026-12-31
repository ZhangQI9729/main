import Kawasaki.ConvolutionBELStrong
import Kawasaki.EnergyFixedMean

/-! Identification everywhere via the restart law, full support and the ordinary Feller property. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace
open Energy Comparison
variable {Y : Ω → Fin 3 → C(Window T,Little H roughOrder)}
  {χ A σ : ℝ} {Q : Measure (Noise T)}
variable {φ ψ : ℕ → ℕ}
variable {L C r₀ : ℝ} {p q : Phase} {n : ℕ} {f : Phase → ℝ}
    {E : Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) 1}
    {κ : Kernel Phase Phase}
variable {W : Type} [m : MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
    {𝓕 : Filtration ℝ m} {V : FieldVersions H W} {U R : WickMap H}
    {F : Family H M (wickScale a d ν) ν A χ (1/(a*d^2))}
open scoped BoundedContinuousFunction

theorem restart_identification {G J : Evolution H M D ν A χ σ T} {X : ℝ → W → Phase}
    (hg : RestartLaw μ 𝓕 X G) (hj : RestartLaw μ 𝓕 X J)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t))
    (hp : (μ.map (X 0)).IsOpenPosMeasure) :
    G.transition = J.transition := by
  refine Kernel.ext fun x => law_ext fun f => ?_
  have he : (⇑(G.applyTest f) : Phase → ℝ) = J.applyTest f := by
    apply pairing_ext (μ := μ.map (X 0))
    intro g
    rw [← hg.first hm g f,← hj.first hm g f]
  exact congrFun he x

theorem family_bel (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ)
    (hs : StationarySolution μ V M a d ν A χ U R)
    (hp : (μ.map (position V 0)).IsOpenPosMeasure)
    (hF : F.Realizes μ V.history (position V)) :
    BELModulus H M a d A χ hν (F.kernel 1) := by
  obtain ⟨E,ψ,hψ,he,hr⟩ := disk_evolution zero_le_one ha hd hν hc hs hp strictMono_id
  have hh : F.kernel 1 = E.transition := restart_identification (hF 1 zero_le_one) hr
    (fun _ _ => position_adapted _ _) hp
  rw [hh]
  exact disk_bel ha hd hν hc (strictMono_id.comp hψ) he

theorem critical_bel (H : Cutoff ρ) (M A : ℝ) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) :
    let χ := d^2/(6*a)
    ∃ (Φ : ProbabilityMeasure Spectrum) (W : Type) (_ : MeasurableSpace W)
      (μ : Measure W) (_ : IsProbabilityMeasure μ) (V : FieldVersions H W)
      (U R : WickMap H) (F : Family H M (wickScale a d ν) ν A χ (1/(a*d^2))),
      Wick.Canonical M a d ν A χ Φ ∧ μ.map V.initial = Φ ∧
      StationarySolution μ V M a d ν A χ U R ∧ F.Realizes μ V.history (position V) ∧
      BELModulus H M a d A χ hν (F.kernel 1) ∧ StrongFeller (F.kernel 1) := by
  intro χ
  obtain ⟨_,_,Φ,W,m,μ,hμ,V,U,R,hg,hi,hs,_⟩ := global_existence H M A ha hd hν (Or.inl rfl)
  have hp : (μ.map (position V 0)).IsOpenPosMeasure := by
    rw [position_law hi]
    exact canonical_support hg H ha hd hν
  have hc : 0 < χ := by unfold χ; positivity
  obtain ⟨F,hF⟩ := family_exists hν hc.le hs hp
  have he := family_bel ha hd hν hc hs hp hF
  exact ⟨Φ,W,m,μ,hμ,V,U,R,F,hg,hi,hs,hF,he,he.strong⟩

end Kawasaki.Convolution

