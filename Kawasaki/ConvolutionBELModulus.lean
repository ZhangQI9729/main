import Kawasaki.ConvolutionBELPass
import Kawasaki.EnergyCylinderClosure

/-! The full time-one bound on bounded Borel tests, with the exact sharp stationary Wick tail. -/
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

def BELModulus (H : Cutoff ρ) (M a d A χ : ℝ) (hν : 0 < ν) (κ : Kernel Phase Phase) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : RealMode → ℝ → Ω → ℝ) (X : Ω → ℝ → RealMode → ℝ)
      (Z : Ω → C(Window 1,Spectrum)) (Y : Ω → Fin 3 → Paths H 1) (C : ℝ),
    TwoSided P B ∧ StationaryConvolution P B a d hν X ∧
    (∀ t, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) ∧
    Limits P H (1/8) 0 (wickScale a d ν) Z Y ∧ Dual ρ C ∧
    Tendsto (tripleTail P H (wickScale a d ν) Z) atTop (𝓝 0) ∧
    ∀ (L r : ℝ) (hr : 0 < r) (p q : Phase), ‖p‖ ≤ L → ‖q‖ ≤ L →
      ∀ f : Phase → ℝ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        |(∫ x, f x ∂κ p) - ∫ x, f x ∂κ q| ≤
          belCost H hr C ν A χ M 1 L (1/(a*d^2)) * ‖p-q‖ +
          2 * tripleTail P H (wickScale a d ν) Z r

theorem disk_bel (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ)
    (hφ : StrictMono φ) (he : DiskEvolution E φ) :
    BELModulus H M a d A χ hν E.transition := by
  obtain ⟨W,mW,μ,hμ,𝓕,G,ht,hg,hg'⟩ := E.wiener
  obtain ⟨S,⟨ξ⟩⟩ := NormalCoordinates.exists_isonormal SpaceTime
  let η := NormalCoordinates.law S
  obtain ⟨B,R,hb,hR,hbr⟩ := full_extension ha hd ht hg ξ
  obtain ⟨F,_,hf,hF⟩ := causal_field ha hd hν
  have hx := hF hb
  obtain ⟨Z,_,hz,hw⟩ := hx.wick 0 1 zero_lt_one
  have hz' : ∀ t, ∀ᵐ w ∂μ.prod η, Z w t = assemble 0 (field F B w t.val) := by simpa using hz
  obtain ⟨Y,hy⟩ := hw H (1/8) (by norm_num) (by norm_num)
  obtain ⟨ψ,hψ,h⟩ := hx.disk_refine hb ha hd zero_lt_one hc hz' hy hφ he
  let u := noisePath ht G
  let z₀ := fun w => state (assemble 0 (field F R w 0))
  have hu : MeasurePreserving u μ E.Q := ⟨noisePath_meas ht hg,hg'.symm⟩
  have hl : ∀ᵐ z ∂μ.prod η, GalerkinOn ht H M (wickScale a d ν) ν A χ (u z.1) (Y z)
      (fun p => E.run p (u z.1)) (φ ∘ ψ) := by
    filter_upwards [h,hbr] with z h₁ h₂
    dsimp only at h₁
    rw [h₂.2.2] at h₁
    exact h₁
  have hh : ∀ᵐ z ∂μ.prod η, ∀ n : ℕ, 0 < n →
      enhancedHeat ht H (wickScale a d ν) ν n (z₀ z.2) (u z.1) =
        triple Z H (1/8) (wickScale a d ν) true n z := by
    filter_upwards [hx.heat_triple hb zero_lt_one hz' hy,hbr] with z h₁ h₂ n hn
    specialize h₁ n hn
    rw [h₂.2.2,before_value hf h₂.1] at h₁
    exact h₁
  refine ⟨_,_,μ.prod η,inferInstance,B,field F B,Z,Y,E.G.C,hb,hx,hz',hy,E.G.dual,
    hy.uniform_tail,?_⟩
  intro L r hr p q hp hq f hm hbound
  exact smooth_closure (fun _ g =>
    bel_pass E E.G.dual hc (by positivity) hr g hp hq hu (hφ.comp hψ) hy hl hh) hm hbound

end Kawasaki.Convolution

