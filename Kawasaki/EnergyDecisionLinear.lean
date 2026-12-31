import Kawasaki.EnergyDerivativePast
import Kawasaki.EnergyChoice

/-! Linearity and delayed use of a bounded countably valued decision. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}


theorem Sparse.sub (hp : Sparse p) (hq : Sparse q) : Sparse (p-q) := by
  obtain ⟨A,ha⟩ := hp
  obtain ⟨B,hb⟩ := hq
  refine ⟨A ∪ B,fun i hi => ?_⟩
  simp only [Finset.mem_union,not_or] at hi
  rw [lp.coeFn_sub,Pi.sub_apply,ha i hi.1,hb i hi.2,sub_zero]

theorem score_sub (hp : Sparse p) (hq : Sparse q) (σ : ℝ) (x : Channels) :
    score σ (p-q) x = score σ p x - score σ q x := by
  obtain ⟨A,ha⟩ := hp
  obtain ⟨B,hb⟩ := hq
  have ha' (i) (hi : i ∉ A ∪ B) := ha i (fun hh => hi (Finset.mem_union_left _ hh))
  have hb' (i) (hi : i ∉ A ∪ B) := hb i (fun hh => hi (Finset.mem_union_right _ hh))
  have hh (i) (hi : i ∉ A ∪ B) : (p-q) i = 0 := by
    rw [lp.coeFn_sub,Pi.sub_apply,ha' i hi,hb' i hi,sub_zero]
  rw [score_eq hh,score_eq ha',score_eq hb',← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lp.coeFn_sub,Pi.sub_apply]
  ring

namespace Decision
variable (d : Decision Q l R) (e : Decision Q l K)

def delay (hl : l ≤ m) : Decision Q m R where
  idx := d.idx
  coeff := d.coeff
  meas := d.meas
  past := d.past.later hl
  sparse := d.sparse
  bound := d.bound

def scale (t : ℝ) : Decision Q l (|t| * R) where
  idx := d.idx
  coeff j := t • d.coeff j
  meas := d.meas
  past := d.past
  sparse j := (d.sparse j).smul _
  bound j := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (d.bound j) (abs_nonneg _)

def difference : Decision Q l (R+K) where
  idx w := Nat.pair (d.idx w) (e.idx w)
  coeff j := d.coeff (Nat.unpair j).1 - e.coeff (Nat.unpair j).2
  meas := (measurable_of_countable (Function.uncurry Nat.pair)).comp (d.meas.prodMk e.meas)
  past := (d.past.pair e.past).comp (Function.uncurry Nat.pair)
  sparse _ := (d.sparse _).sub (e.sparse _)
  bound _ := (norm_sub_le _ _).trans (add_le_add (d.bound _) (e.bound _))

theorem difference_value (w : Noise T) : (d.difference e).value w = d.value w - e.value w := by
  simp [value,difference]

end Decision

end Kawasaki.Energy

