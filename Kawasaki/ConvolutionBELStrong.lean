import Kawasaki.ConvolutionBELModulus
import Kawasaki.EnergyStrong

/-! Let the two initial conditions approach one another first, using the uniform Wick tail to choose the radius. -/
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

theorem BELModulus.tv (h : BELModulus H M a d A χ hν κ) (x : Phase)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ f : Phase → ℝ, Measurable f → (∀ z, ‖f z‖ ≤ 1) →
      |(∫ z, f z ∂κ y) - ∫ z, f z ∂κ x| < ε := by
  obtain ⟨Ω,m,P,hP,B,X,Z,Y,C,_,_,_,_,_,ht,hu⟩ := h
  obtain ⟨r,hr,hl⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually_lt_const (show 0 < ε/4 by positivity))).exists
  let L := ‖x‖+1
  let K := belCost H hr C ν A χ M 1 L (1/(a*d^2))
  have hx : ‖x‖ < L := lt_add_one _
  have hg : Tendsto (fun y => K * ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 x)).sub_const x).norm.const_mul K
  filter_upwards [(continuous_norm.tendsto x).eventually_lt_const hx,
    hg.eventually_lt_const (show 0 < ε/2 by positivity)] with y hy hk f hm hb
  refine (hu L r hr y x hy.le hx.le f hm hb).trans_lt ?_
  change K * ‖y-x‖ + _ < ε
  linarith

theorem BELModulus.strong (h : BELModulus H M a d A χ hν κ) : StrongFeller κ := by
  intro f hf B hb
  let b := max B 1
  have hp : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let g (x : Phase) := f x / b
  have hm : Measurable g := hf.div_const b
  have hg (x : Phase) : ‖g x‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,one_mul]
    exact (hb x).trans (le_max_left _ _)
  have hc : Continuous (fun x => ∫ y, g y ∂κ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.tv x hε] with y hy
    rw [Real.dist_eq]
    exact hy g hm hg
  convert hc.mul continuous_const (g := fun _ => b) using 1
  ext1 x
  dsimp only [g,Pi.mul_apply]
  rw [integral_div,div_mul_cancel₀ _ hp.ne']

end Kawasaki.Convolution

