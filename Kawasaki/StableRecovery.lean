import Kawasaki.StableModes

/-! A measurable recovery of the entire real spectrum, simultaneously
for all nonnegative times and all the solution's regularity indices. -/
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

abbrev Input := Spectrum × (RealMode → ℝ≥0 → ℝ)

def response (a d ν A t : ℝ) (i : RealMode) (B : ℝ≥0 → ℝ) :=
  limUnder atTop (convolution (driver a d i B) (damping ν A i) t)

def evolve (a d ν A t : ℝ) (z : Input) (i : RealMode) :=
  kernel (damping ν A i) t 0 * RealMode.read z.1 i + response a d ν A t i (z.2 i)

def solve (a d ν A t : ℝ) (z : Input) := RealMode.assemble (z.1 0) (evolve a d ν A t z)

theorem response_meas (a d ν A t : ℝ) (i : RealMode) : Measurable (response a d ν A t i) := by
  let f (n : ℕ) (B : ℝ≥0 → ℝ) := convolution (driver a d i B) (damping ν A i) t n
  have hm (n : ℕ) : Measurable (f n) := by
    unfold f convolution JumpSystem.timeSum driver
    exact Finset.measurable_sum _ fun _ _ => measurable_const.mul
      ((measurable_const.mul (measurable_pi_apply _)).sub
        (measurable_const.mul (measurable_pi_apply _)))
  exact (StronglyMeasurable.limUnder (l := atTop) (f := f) (fun n => (hm n).stronglyMeasurable)).measurable

theorem solve_meas (a d ν A t : ℝ) : Measurable (solve a d ν A t) := by
  have he : Measurable (evolve a d ν A t) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_const.mul ((RealMode.read_cont i).measurable.comp measurable_fst)).add
      ((response_meas a d ν A t i).comp ((measurable_pi_apply i).comp measurable_snd))
  exact RealMode.assemble_cont.measurable.comp
    (((measurable_pi_apply 0).comp measurable_fst).prodMk he)

def input (Y : FieldVersions H W) (N : Probe → ℝ → W → ℝ) (a d : ℝ) (w : W) : Input :=
  (Y.initial w,noises N a d w)

omit [IsProbabilityMeasure P] in
theorem recover (h : FieldSolution P Y m₀ a d ν A 0 U V) (ha : 0 < a) (hd : 0 < d)
    (he : ∀ p, ∀ᵐ w ∂P, ∀ r, 0 ≤ r → N p r w = fieldMP Y V ν A 0 p r w) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → ∀ s : ℝ, ∀ hs : 0 < s,
      solve a d ν A t (input Y N a d w) = coeff H (-s) (Y.field hs t w) := by
  filter_upwards [mode_equation ha hd he,h.mass] with w hw hm t ht s hs
  have hu := hm t ht 1 zero_lt_one
  have h0 := hm 0 le_rfl 1 zero_lt_one
  have hm' : Y.initial w 0 = coeff H (-1) (Y.field zero_lt_one t w) 0 := h0.1.trans hu.1.symm
  have hr : evolve a d ν A t (input Y N a d w) =
      RealMode.read (coeff H (-1) (Y.field zero_lt_one t w)) := by
    funext i
    have hg := ((hw i t).recover (mode_cont Y i w) ⟨ht,le_rfl⟩).limUnder_eq
    unfold evolve response input
    simp only [hg,← initial_eq Y i w,← mode_eq Y i w ht,add_sub_cancel]
  rw [solve,hr,show (input Y N a d w).1 = Y.initial w from rfl,hm',RealMode.assemble_read hu.2]
  exact Y.consistent zero_lt_one hs w ht

end OU
end Kawasaki
