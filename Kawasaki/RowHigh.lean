import Kawasaki.NestedHigh

/-! Equation (highq) for any finite combination of site and filtered rows on the same grid. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}
open Nested
variable {ι : Type} [Fintype ι] {q : ℝ} {U : ι → Grid N → ℝ}
  (k : Scale K β θ Q δ m c B)
include k

def rowFamily (K : Kac (Grid N)) (Q θ δ : ℝ) (U : ι → Grid N → ℝ) (T : ℝ) :=
  fun i => siteJump K Q θ δ (U i) T

def pairPrice (B q : ℝ) := rowPrice B 2 + rowPrice B q

omit k in
theorem pairPrice_pos (hb : 0 < B) (q : ℝ) : 0 < pairPrice B q :=
  add_pos (rowPrice_pos hb 2) (rowPrice_pos hb q)

omit [Fintype ι] in
theorem Scale.factors (hq : 2 ≤ q) (hu : ∀ i, centerVec (U i) ∈ bandBox N) (T : ℝ) :
    let F := rowFamily K Q θ δ U T
    let ν := upsilon N Q T
    let W := pairPrice B q * √(width N)
    Family ν q F ∧
    (∀ i b, lpNorm (F i) (ENNReal.ofReal (Nested.rank q b)) ν ≤ W) ∧
    ∀ i, lpNorm (F i) (ENNReal.ofReal q) ν ≤ δ^(1-2/q)*W := by
  intro F ν W
  have hw := width_one N
  have hw' := zero_lt_one.trans_le hw
  have hd := k.hd
  have he (i b) := k.bq (rank_ge hq b) (hu i) T
  refine ⟨⟨fun i => site_jump_measurable k.invariant _ _ _ _ _,
    fun i b => (he i b).2.2.1⟩,?_⟩
  have hl (i : ι) (p : ℝ) (hp : p = 2 ∨ p = q) :
      lpNorm (F i) (ENNReal.ofReal p) ν ≤ δ^(1-2/p)*W := by
    have hp' : 2 ≤ p := by rcases hp with rfl|rfl <;> linarith
    have hc : rowPrice B p ≤ pairPrice B q := by
      rcases hp with rfl|rfl
      · exact le_add_of_nonneg_right (rowPrice_pos k.hB _).le
      exact le_add_of_nonneg_left (rowPrice_pos k.hB _).le
    apply (k.bq hp' (hu i) T).2.2.2.trans
    rw [mul_comm (rowPrice _ _),mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul hc ?_ (by positivity)
      (pairPrice_pos k.hB _).le) (by positivity)
    rw [sqrt_eq_rpow,one_div]
    exact rpow_le_rpow_of_exponent_le hw (inv_anti₀ (by norm_num) hp')
  refine ⟨fun i b => (hl i _ (rank_cases q b)).trans ?_,fun i => hl i q (.inr rfl)⟩
  apply mul_le_of_le_one_left (mul_nonneg (pairPrice_pos k.hB _).le (sqrt_nonneg _))
  exact rpow_le_one hd.le k.unit (sub_nonneg.mpr
    (div_le_one_of_le₀ (rank_ge hq b) (by linarith [rank_ge hq b])))

theorem Scale.highq (hq : 2 ≤ q) (hu : ∀ i, centerVec (U i) ∈ bandBox N) (T : ℝ)
    (V : ι → ℝ) {ps : List Bool} (hp : true ∈ ps) :
    Nested.mixed (upsilon N Q T) q (rowFamily K Q θ δ U T) ps V ≤
      (∑ i, |V i|) * (δ^(1-2/q) * (pairPrice B q * √(width N))^ps.length) := by
  obtain ⟨hf,hg,hi⟩ := k.factors hq hu T
  exact hf.high hq (mul_nonneg (pairPrice_pos k.hB _).le (sqrt_nonneg _))
    (rpow_nonneg k.hd.le _) hg hi V hp

end Kawasaki.Auxiliary

