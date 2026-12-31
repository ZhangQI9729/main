import Kawasaki.RoughBound
import Kawasaki.WeakApproximation

/-! l:criticalmom. A stationary joint law with a polylogarithmic bound
for every integer moment of the three sup norms. -/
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

theorem pair_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (x+y)^p ≤ 2^p*(x^p+y^p) := by
  simpa only [rpow_natCast] using sum_power_bound hx hy (Nat.cast_nonneg p)

def roughCost (D r B : ℝ) (p : ℕ) :=
  2^p*(roughFactor D r B ^p+34^p*logMoment B p)

theorem roughCost_pos (hD : 0 < D) (hB : 0 < B) (r : ℝ) (p : ℕ) :
    0 < roughCost D r B p := by
  have := roughFactor_pos hD hB r
  have := logMoment_pos hB.le p
  unfold roughCost; positivity

structure Rough (K : Kac (Grid N)) (β Q δ : ℝ) (m : ℤ) (B D r : ℝ) (P : Measure (State N)) :
    Prop extends Steady K β 1 Q δ m P where
  estimate : ∀ p : ℕ, (∫ w, rough K δ w ^ p ∂P) ≤ roughCost D r B p * width N^p

theorem Critical.rough_law (a : Critical K β Q δ m c B D r C)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
    (h : Chain (K.auxStationary β hQ m hm hp) μ X) :
    Rough K β Q δ m B D r (μ.map (fun w => (X 0 w,remainder K β 1 Q δ X 0 w))) := by
  let Y := remainder K β 1 Q δ X
  have hy : Driven h Y (velocity K β 1 Q δ) :=
    driven h a.invariant a.stable (by linarith [a.sector]) δ
  let F (w : Ω) := (X 0 w,Y 0 w)
  have hf : Measurable F := hy.pair 0
  haveI hh := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
  have hh' := steady h hy (remainder_center _ _ _ _ _ _ _)
  refine ⟨hh',?_⟩
  intro p
  have hc : Continuous (fun w => rough K δ w ^ p) := (cont_rough K δ).pow p
  have hi : Integrable (fun w => rough K δ (F w) ^ p) μ :=
    (hh'.int hc).comp_measurable hf
  rw [integral_map hf.aemeasurable hc.aestronglyMeasurable]
  let U := maxNoise K β 1 Q δ X (-1)
  obtain ⟨hu,he⟩ := noise_moments h a.sector a.temp a.hd a.hq a.invariant a.stable
    a.symbol_small a.hB.le a.trace a.linear a.unit (-1)
  have hu' : Integrable (fun w => ‖U w‖^p) μ := by
    simpa only [rpow_natCast] using hu.norm_rpow (Nat.cast_nonneg p)
  let L := roughFactor D r B * width N
  have hL := mul_nonneg (roughFactor_pos a.hD a.hB r).le (zero_le_one.trans (width_one N))
  have hj : Integrable (fun w => 2^p*(L^p+34^p*‖U w‖^p)) μ :=
    ((integrable_const _).add (hu'.const_mul _)).const_mul _
  refine (integral_mono_ae hi hj ?_).trans ?_
  · filter_upwards [a.rough_bound h] with w hw
    have hl : rough K δ (F w) ≤ L+34*‖U w‖ :=
      hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))
    apply (pow_le_pow_left₀ (zero_le_one.trans (rough_one _ _ _)) hl p).trans
    simpa only [L,mul_pow] using pair_power hL (by positivity : 0 ≤ 34*‖U w‖) p
  · erw [integral_const_mul,integral_add (integrable_const _) (hu'.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (he p)
      (show (0:ℝ) ≤ 34^p by positivity))) (show (0:ℝ) ≤ 2^p by positivity)).trans
    unfold L roughCost
    rw [mul_pow]
    exact le_of_eq (by ring)

theorem Critical.rough_exists (a : Critical K β Q δ m c B D r C)
    (hm : |m| ≤ (Fintype.card (Grid N) : ℤ)) (hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]) :
    ∃ P : Measure (State N), IsProbabilityMeasure P ∧ Rough K β Q δ m B D r P := by
  obtain ⟨Ω,mΩ,μ,X,_,h⟩ := chain_exists (K.auxStationary β a.hQ.le m hm hp)
  have hy := driven h a.invariant a.stable (by linarith [a.sector]) δ
  exact ⟨_,Measure.isProbabilityMeasure_map (hy.pair 0).aemeasurable,a.rough_law h⟩

end Kawasaki.Auxiliary
