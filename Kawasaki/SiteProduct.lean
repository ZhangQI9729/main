import Kawasaki.PolarProduct
import Kawasaki.VarianceBox

/-! Comparing every mixed site moment. Repetitions of a site are
allowed in the polarization identity. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}
variable {ι : Type} [Fintype ι]

def pointRow (x i : Grid N) : ℝ := if i = x then 1 else 0

theorem eval_point (x : Grid N) (y : Grid N → ℝ) : evaluate (pointRow x) y = y x := by
  simp [evaluate,pointRow]

theorem mass_point (x : Grid N) : mass (pointRow x) = 1 := by simp [mass,pointRow,apply_ite abs]

def siteRow (x : ι → Grid N) (S : Finset ι) := ∑ i ∈ S, pointRow (x i)

theorem mass_sites (x : ι → Grid N) (S : Finset ι) :
    mass (siteRow x S) ≤ (Fintype.card ι:ℝ)+1 := by
  apply (mass_sum S (fun i => pointRow (x i))).trans
  simp only [mass_point,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_univ S)).trans (le_add_of_nonneg_right zero_le_one)

def polarWeight (S : Finset ι) := (-1:ℝ)^(Fintype.card ι-S.card)

theorem polar_eval (x : ι → Grid N) (y : Grid N → ℝ) :
    ((Fintype.card ι).factorial:ℝ)*(∏ i, y (x i)) =
      ∑ S ∈ (univ : Finset ι).powerset, polarWeight S * evaluate (siteRow x S) y ^ Fintype.card ι := by
  simpa only [siteRow,polarWeight,evaluate_sum,eval_point,card_univ] using
    polarization univ (fun i => y (x i))

theorem polar_expect {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → Grid N → ℝ}
    (h : ∀ u, AllLp μ (fun w => evaluate u (Y w))) (x : ι → Grid N) :
    ((Fintype.card ι).factorial:ℝ)*(∫ w, ∏ i, Y w (x i) ∂μ) =
      ∑ S ∈ (univ : Finset ι).powerset, polarWeight S *
        ∫ w, evaluate (siteRow x S) (Y w) ^ Fintype.card ι ∂μ := by
  rw [← integral_const_mul]
  simp_rw [polar_eval]
  rw [integral_finset_sum]
  · exact sum_congr rfl fun _ _ => integral_const_mul _ _
  · exact fun S _ => (((h (siteRow x S)).npow _).integrable.const_mul _)

def siteCost (B c D r : ℝ) (p : ℕ) :=
  2^p * (2*((p:ℝ)+1))^p * momentCost B c D r p

theorem siteCost_pos (hB : 0 < B) (hc : 0 < c) (hD : 0 < D) (r : ℝ) (p : ℕ) :
    0 < siteCost B c D r p := by
  have := momentCost_pos hB hc hD r p; unfold siteCost; positivity

variable (a : Critical K β Q δ m c B D r C) (h : Rough K β Q δ m B D r P)

include a in
theorem Critical.gaussLp (u : Grid N → ℝ) :
    AllLp (gaussianMeasure K Q) (fun z => evaluate u (gaussianGrid N 1 z)) := by
  rw [evaluate_grid]; exact lin_lp a.cov.nonnegative _

include a h in
theorem Rough.site_product (x : ι → Grid N) :
    let p := Fintype.card ι
    |(∫ w, ∏ i, noise K δ w (x i) ∂P) -
      (∫ z, ∏ i, gaussianGrid N 1 z (x i) ∂gaussianMeasure K Q)| ≤
      siteCost B c D r p*δ*width N^(p+1) := by
  let p := Fintype.card ι
  have hf : (1:ℝ) ≤ (Fintype.card ι).factorial := by exact_mod_cast Nat.factorial_pos _
  have hn (u : Grid N → ℝ) : AllLp P (fun w => evaluate u (noise K δ w)) :=
    h.allLp (project_cont K δ u)
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) hf)
  rw [← abs_of_nonneg (zero_le_one.trans hf),← abs_mul,
    mul_sub,polar_expect hn,polar_expect a.gaussLp,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let E := (2*((p:ℝ)+1))^p*(momentCost B c D r p*δ*width N^(p+1))
  apply le_trans (b := ∑ _S ∈ (univ : Finset ι).powerset, E)
  · refine sum_le_sum fun S _ => ?_
    rw [← mul_sub,abs_mul,polarWeight,abs_pow,abs_neg,abs_one,one_pow,_root_.one_mul,
      a.gaussian_moment]
    exact Rough.arbitrary a h (by positivity) (mass_sites x S) _
  · simp only [sum_const,nsmul_eq_mul,card_powerset,card_univ,Nat.cast_pow,Nat.cast_ofNat]
    unfold E p siteCost
    exact le_of_eq (by ring)

end Kawasaki.Auxiliary
