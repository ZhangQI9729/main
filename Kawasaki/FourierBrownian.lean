import Kawasaki.RealModes
import Kawasaki.GlobalMartingale
import Kawasaki.BrownianMotion

/-! §6 l:conservative-noise, Brownian coordinates. The normalization
applies to any orthogonal family of gradients, in particular to the
real sine and cosine family just constructed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
variable {a d ν A χ m₀ : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

def sigmaStar (a d : ℝ) := Real.sqrt (1/(a*d^2))

theorem sigmaStar_pos (ha : 0 < a) (hd : 0 < d) : 0 < sigmaStar a d := by
  unfold sigmaStar; positivity

theorem sigmaStar_sq (ha : 0 < a) (hd : 0 < d) : sigmaStar a d ^ 2 = 1/(a*d^2) :=
  Real.sq_sqrt (by positivity)

def normalizedNoise (N : Probe → ℝ → W → ℝ) (a d : ℝ) (p : ι → Probe) (ω : ι → ℝ) (i : ι) :=
  (sigmaStar a d * Real.sqrt (ω i))⁻¹ • N (p i)

structure BrownianFamily (P : Measure W) (𝓕 : Filtration ℝ m) (B : ι → ℝ → W → ℝ) : Prop where
  scalar : ∀ i, IsBrownian P 𝓕 (B i)
  independent : iIndepFun (fun i w (t : ℝ≥0) => B i t.val w) P
  joint : ∀ {J : Type} [Fintype J] {f : J → ι}, Function.Injective f →
    ∀ s t, 0 ≤ s → s ≤ t → ConditionalLaw P (𝓕 s) (jointInc (B ∘ f) s t)
      (normalProduct fun _ => t-s)
  initial : ∀ {E : Type} [MeasurableSpace E] {Z : W → E}, Measurable[𝓕 0] Z →
    IndepFun Z (fun w i (t : ℝ≥0) => B i t.val w) P

theorem GlobalDiagonal.standard (h : GlobalDiagonal P 𝓕 B (fun _ => 1)) :
    BrownianFamily P 𝓕 B where
  scalar i := h.brownian i rfl
  independent := h.independent
  joint hf s t hs hst := by
    simpa only [mul_one] using (h t (hs.trans hst)).finite hs hst le_rfl hf
  initial hz := h.independent_initial hz

namespace ProbeMartingales
variable (h : ProbeMartingales P 𝓕 a d N)
include h

omit [IsProbabilityMeasure P] in
theorem normalized (ha : 0 < a) (hd : 0 < d) (p : ι → Probe) (ω : ι → ℝ)
    [DecidableEq ι] (hω : ∀ i, 0 < ω i)
    (hg : ∀ i j, (p i).energy (p j) a d = if i = j then 1/(a*d^2)*ω i else 0) :
    GlobalDiagonal P 𝓕 (normalizedNoise N a d p ω) (fun _ => 1) := by
  intro T hT
  let r (i : ι) := (sigmaStar a d * Real.sqrt (ω i))⁻¹
  have hc (i j : ι) := (h.bracket T hT (p i) (p j)).rescale (r i) (r j)
  constructor
  · intro i
    have he : r i * (r i * (p i).energy (p i) a d) = 1 := by
      rw [hg,if_pos rfl,← mul_assoc,← sq]
      unfold r
      rw [inv_pow,mul_pow,sigmaStar_sq ha hd,Real.sq_sqrt (hω i).le]
      have := hω i
      exact inv_mul_cancel₀ (by positivity)
    simpa only [he] using hc i i
  · intro i j hij
    simpa only [hg,if_neg hij,mul_zero] using hc i j

def fourierNoise (N : Probe → ℝ → W → ℝ) (a d : ℝ) :=
  normalizedNoise N a d RealMode.probe RealMode.rate

omit [IsProbabilityMeasure P] in
theorem fourier (ha : 0 < a) (hd : 0 < d) :
    GlobalDiagonal P 𝓕 (fourierNoise N a d) (fun _ => 1) :=
  h.normalized ha hd _ _ RealMode.rate_pos (fun i j => RealMode.energy i j a d)

end ProbeMartingales

open ProbeMartingales

theorem FieldSolution.brownian (h : FieldSolution P Y m₀ a d ν A χ U V) (ha : 0 < a) (hd : 0 < d) :
    ∃ N, ProbeMartingales P Y.history a d N ∧
      (∀ p, ∀ᵐ w ∂P, ∀ t, 0 ≤ t → N p t w = fieldMP Y V ν A χ p t w) ∧
      BrownianFamily P Y.history (fourierNoise N a d) ∧
      IndepFun (Y.field zero_lt_one 0) (fun w i (t : ℝ≥0) => fourierNoise N a d i t.val w) P := by
  obtain ⟨N,hN,e⟩ := h.martingales
  have hf := (hN.fourier ha hd).standard
  refine ⟨N,hN,e,hf,hf.initial ?_⟩
  rw [← Y.state_eq zero_lt_one le_rfl]
  exact (h.adapted 1 zero_lt_one 0).measurable

end Kawasaki
