import Kawasaki.ConvolutionDeterministic

/-! Orthogonality of disjoint time cells gives the exact Itô isometry on each mesh. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}
variable {B : RealMode → ℝ → Ω → ℝ} {ι : Type} [Fintype ι]
variable {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B' : RealMode → ℝ → Ω' → ℝ} {n : ℕ}
open JumpSystem
open Finset hiding Ioc Icc Ioo Iic Ioi
variable {l m : ℕ}

def cell (a d : ℝ) (i : RealMode) (u t : ℝ) (n l : ℕ) :=
  edge a d i (node u t n l) (node u t n (l+1))

def step (a d : ℝ) (i : RealMode) (u t : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∑ l ∈ range (n+1), f (node u t n l) • cell a d i u t n l

theorem cell_gram (ha : 0 < a) (hd : 0 < d) (i : RealMode)
    (hut : u ≤ t) (n l m : ℕ) :
    inner ℝ (cell a d i u t n l) (cell a d i u t n m) =
      if l = m then JumpSystem.gap u t n else 0 := by
  have he (l m : ℕ) (hlm : l < m) :
      Disjoint (Ioc (node u t n l) (node u t n (l+1)))
        (Ioc (node u t n m) (node u t n (m+1))) :=
    Set.disjoint_left.mpr fun x hx hy =>
      not_lt.mpr (hx.2.trans (node_mono hut n hlm)) hy.1
  split
  next h =>
    subst m
    rw [real_inner_self_eq_norm_sq,cell,edge_norm ha hd _ (node_mono hut _ (Nat.le_succ _)),
      node_sub]
  next h => exact disjoint _ _ ha hd (Or.inr
    ((lt_or_gt_of_ne h).elim (he l m) (fun hh => (he _ _ hh).symm)))

theorem step_square (ha : 0 < a) (hd : 0 < d) (i : RealMode)
    (hut : u ≤ t) (f : ℝ → ℝ) (n : ℕ) :
    ‖step a d i u t f n‖^2 = timeSum u t n (fun s v => f s ^ 2 * (v-s)) := by
  rw [← real_inner_self_eq_norm_sq,step,timeSum]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    cell_gram ha hd i hut,mul_ite,mul_zero,node_sub]
  apply sum_congr rfl
  intro l hl
  simp [hl,sq,mul_assoc]

theorem step_inner (ha : 0 < a) (hd : 0 < d) (i : RealMode)
    (hut : u ≤ t) (hf : Continuous f) (n : ℕ) :
    inner ℝ (step a d i u t f n) (weighted a d i hf u t) =
      timeSum u t n (fun s v => f s * ∫ x in s..v, f x) := by
  rw [step,sum_inner,timeSum]
  apply sum_congr rfl
  intro l hl
  obtain ⟨hs,hsv,hv⟩ := node_bounds hut hl
  rw [real_inner_smul_left,cell,edge_inner ha hd i hf hs hsv hv]

end Kawasaki.Convolution

