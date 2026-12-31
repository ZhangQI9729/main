import Kawasaki.StableRecovery

/-! Causality of the mode reconstruction and pathwise uniqueness
up to a prescribed time T in the linear regime. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
variable {a d ν A χ m₀ : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
variable {T t s : ℝ}
namespace OU
open ProbeMartingales
open JumpSystem

theorem response_causal (a d ν A : ℝ) (i : RealMode) (ht : t ∈ Icc 0 T)
    {B C : ℝ≥0 → ℝ} (h : ∀ r : ℝ≥0, r.val ≤ T → B r = C r) :
    response a d ν A t i B = response a d ν A t i C := by
  have he (r : ℝ) (hr : r ∈ Icc 0 t) : driver a d i B r = driver a d i C r := by
    have hm : r.toNNReal.val ≤ T := (Real.coe_toNNReal _ hr.1).le.trans (hr.2.trans ht.2)
    rw [driver,driver,h r.toNNReal hm]
  unfold response
  apply congrArg (limUnder atTop)
  funext n
  unfold convolution timeSum
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hl,hm,hr⟩ := node_bounds ht.1 hj
  dsimp only
  rw [he _ ⟨hl.trans hm,hr⟩,he _ ⟨hl,hm.trans hr⟩]

theorem solve_causal (a d ν A : ℝ) (ht : t ∈ Icc 0 T) {z z' : Input} (he : z.1 = z'.1)
    (hn : ∀ i (r : ℝ≥0), r.val ≤ T → z.2 i r = z'.2 i r) :
    solve a d ν A t z = solve a d ν A t z' := by
  have hm : evolve a d ν A t z = evolve a d ν A t z' := by
    funext i
    rw [evolve,evolve,he,response_causal _ _ _ _ i ht (hn i)]
  rw [solve,solve,he,hm]

variable {Y' : FieldVersions H W} {U' V' : WickMap H} {N' : Probe → ℝ → W → ℝ}

omit [IsProbabilityMeasure P] in
theorem pathwise (h : FieldSolution P Y m₀ a d ν A 0 U V)
    (h' : FieldSolution P Y' m₀ a d ν A 0 U' V') (ha : 0 < a) (hd : 0 < d)
    (he : ∀ p, ∀ᵐ w ∂P, ∀ r, 0 ≤ r → N p r w = fieldMP Y V ν A 0 p r w)
    (he' : ∀ p, ∀ᵐ w ∂P, ∀ r, 0 ≤ r → N' p r w = fieldMP Y' V' ν A 0 p r w)
    (h0 : Y.initial =ᵐ[P] Y'.initial)
    (hn : ∀ i, ∀ᵐ w ∂P, ∀ r : ℝ≥0, r.val ≤ T → noises N a d w i r = noises N' a d w i r) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ hs : 0 < s, Y.field hs t w = Y'.field hs t w := by
  filter_upwards [recover h ha hd he,recover h' ha hd he',h0,ae_all_iff.mpr hn]
    with w hw hw' hz hb t ht s hs
  apply coeff_injective H (-s)
  rw [← hw t ht.1 s hs,← hw' t ht.1 s hs]
  exact solve_causal _ _ _ _ ht hz hb

end OU
end Kawasaki
