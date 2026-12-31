import Kawasaki.RowGram

/-! The all-quadratic norm of either the ordered kernel or a difference of ordered kernels, evaluated before any estimates. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}
open scoped ComplexConjugate
variable {q J : ℝ} {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {x y : Grid N}
    {U V : Grid N → Grid N → ℝ}
variable (k : Scale K β θ Q δ m c B)
include k

omit k in
theorem flat_order {A ι : Type} [MeasurableSpace A] [Fintype ι] (ν : Measure A)
    (F : ι → A → ℝ) (j : ℕ) (c : ι → ℝ) (q : ℝ) :
    Nested.mixed ν q F (Nested.flat j) c = Nested.mixed ν 2 F (Nested.flat j) c := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
    rw [show Nested.flat (j+1) = false :: Nested.flat j from List.replicate_succ,
      Nested.mixed,Nested.mixed]
    simp only [ih,Nested.rank,Bool.false_eq_true,if_false]

theorem Scale.tensor_rows {ι : Type} [Fintype ι] (L : ι → Grid N → ℝ)
    (A : ι → box N → ℝ) (T : ℝ)
    (hL : ∀ x y, (∫ z, siteJump K Q θ δ (L x) T z * siteJump K Q θ δ (L y) T z
      ∂upsilon N Q T) = 4/auxFloor * Chaos.cov (weights N (K.auxVariance Q θ)) (A x) (A y))
    (f : ι → ℝ) (j : ℕ) (q : ℝ) :
    Nested.mixed (upsilon N Q T) q (rowFamily K Q θ δ L T) (Nested.flat j) f ^ 2 =
      (4/auxFloor)^j * Chaos.gram (weights N (K.auxVariance Q θ)) j univ A f := by
  have he : Nested.Family (upsilon N Q T) 2 (rowFamily K Q θ δ L T) := by
    refine ⟨fun _ => site_jump_measurable k.invariant _ _ _ _ _,fun i b => ?_⟩
    rw [show Nested.rank 2 b = 2 by simp [Nested.rank],ENNReal.ofReal_ofNat]
    exact k.site_lp_two (L i) T
  rw [flat_order,he.tensor le_rfl,Chaos.gram,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [rowFamily,rowFamily,hL,mul_pow]
  ring

theorem Scale.tensor_single (hU : MultRow U ψ) (T : ℝ) (f : Grid N → ℝ) (j : ℕ) (q : ℝ) :
    Nested.mixed (upsilon N Q T) q (rowFamily K Q θ δ U T) (Nested.flat j) f ^ 2 =
      (4/auxFloor)^j * walk (Chaos.spectrum N (K.auxVariance Q θ) ψ ψ) (Chaos.intensity f) j 0 := by
  rw [k.tensor_rows U (Chaos.basis N ψ) T (k.gram_cov hU hU T),Chaos.gram,
    tested_eq f j (basis_link hU.1 hU.1 (variance_even K Q θ) (by simp [Kac.auxVariance]) N)]

theorem Scale.tensor_pair (hU : MultRow U ψ) (hV : MultRow V φ)
    (T : ℝ) (f : Grid N → ℝ) (j : ℕ) (q : ℝ) :
    let w := K.auxVariance Q θ
    let P a b := walk (Chaos.spectrum N w a b) (Chaos.intensity f) j 0
    Nested.mixed (upsilon N Q T) q (rowFamily K Q θ δ (pairRows U V) T) (Nested.flat j)
        (signed f) ^ 2 =
      (4/auxFloor)^j * (P ψ ψ - P ψ φ + (P φ φ - P φ ψ)) := by
  intro w P
  let A := pairRows (Chaos.basis N ψ) (Chaos.basis N φ)
  let L := pairRows U V
  have he (x y : Bool × Grid N) :
      (∫ z, siteJump K Q θ δ (L x) T z * siteJump K Q θ δ (L y) T z ∂upsilon N Q T) =
        4/auxFloor * Chaos.cov (weights N w) (A x) (A y) := by
    rcases x with ⟨_|_,x⟩ <;> rcases y with ⟨_|_,y⟩
    · exact k.gram_cov hV hV T x y
    · exact k.gram_cov hV hU T x y
    · exact k.gram_cov hU hV T x y
    exact k.gram_cov hU hU T x y
  have hp (a b) (ha : EvenSymbol a) (hb : EvenSymbol b) :=
    tested_eq f j (basis_link ha hb (variance_even K Q θ) (by simp [Kac.auxVariance]) N)
  have expand (F : Bool × Grid N → ℝ) : (∑ z, F z) = ∑ x, F (true,x) + ∑ x, F (false,x) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
  rw [k.tensor_rows L A T he]
  simp only [Chaos.gram,A,expand,signed,pairRows,Bool.false_eq_true,if_false,if_true,mul_neg,
    neg_mul,neg_neg,sum_neg_distrib,sum_add_distrib,hp ψ ψ hU.1 hU.1,hp φ φ hV.1 hV.1,
    hp ψ φ hU.1 hV.1,hp φ ψ hV.1 hU.1,P,w]
  ring

end Kawasaki.Auxiliary

