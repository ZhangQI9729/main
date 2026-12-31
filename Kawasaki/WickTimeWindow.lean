import Kawasaki.WickTimeControl

/-! Dyadic time-uniform Wick estimates from polynomial bounds for the finite-dimensional increments. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}
variable {e : Bool} {y : ℕ → ℝ} (hy : Chaos.unitRadii y)
variable (hZ : StronglyMeasurable Z) (hz : Marginals P Z M D)
    (ht : CutoffIncrements P H s D m Z L e y) (hT : 0 < T) (hD : 0 < D) (hm : m ≤ 4)
include hy hz hZ ht hT hD hm

theorem CutoffIncrements.window (hp : 3 ≤ p) (hr : 2*L+4 ≤ r) (hr' : r ≤ p)
    (hs : 2*r+2 < s*(2*p:ℕ)) :
    ∃ C, WindowEstimate P (pathPair H s D m Z e y) (2*p) C := by
  obtain ⟨A,hA,hu⟩ := Chaos.high_window H M hD e hy (by omega) hr' hs hm
  obtain ⟨B,hB,hv⟩ := ht p hp
  let B' := (2:ℝ)^(2*p)*(B+B)
  have hB' : 0 ≤ B' := by unfold B'; positivity
  refine ⟨3^(2*p)*(2*A+64*B'*T^p),CutoffIncrements.all hZ hz ht hT,by omega,by positivity,?_⟩
  intro n b i hi hj
  let G := pathPair H s D m Z e y
  have hl t := (hz.pair_lp H s m e y b i t).sub (hz.pair_lp H s m e y false (2^n) t)
  have hw := (hv n b i hj).sub (hv n false (2^n) (hi.trans hj)) (hz.pair_lp _ _ _ e y _ _) (hz.pair_lp _ _ _ e y _ _)
  have hc : 2^(2*p)*(B*((2:ℝ)^n)^(L*p)+B*((2:ℝ)^n)^(L*p)) = B'*((2:ℝ)^n)^(L*p) := by
    unfold B'; ring
  rw [hc] at hw
  apply TimeGrid.balanced (F := G b i - G false (2^n)) hT hp hr hA hB'
    ((pathPair_meas hZ _ _ _ _ e y _ _).sub (pathPair_meas hZ _ _ _ _ e y _ _)).aestronglyMeasurable
  · intro t
    refine ⟨TimeGrid.norm_int (hl t) _,?_⟩
    have he := hu n b i hi hj
    have hh := ((Chaos.radiusPair_cont H (-s) D m e y b i).sub
      (Chaos.radiusPair_cont H (-s) D m e y false (2^n))).norm.pow (2*p)
    rw [← (hz t).map_eq,integral_map (hz t).measurable.aemeasurable
      hh.aestronglyMeasurable] at he
    exact he
  exact fun t u h => ⟨TimeGrid.norm_int ((hl u).sub (hl t)) _,hw t u h⟩

theorem CutoffIncrements.joint (hs : 0 < s) :
    JointCauchy P (pathPair H s D m Z e y) := by
  intro q hq
  let r := 2*L+4
  obtain ⟨p,hp⟩ := exists_nat_gt (max (r:ℝ) (max q ((2*r+2)/s)))
  obtain ⟨hr,hq',hp'⟩ := And.imp_right max_lt_iff.mp (max_lt_iff.mp hp)
  have hr' : r ≤ p := (Nat.cast_lt.mp hr).le
  have hp'' : 3 ≤ p := by unfold r at hr'; omega
  have hh : 2*r+2 < s*(2*p:ℕ) := by
    push_cast
    nlinarith [(div_lt_iff₀ hs).mp hp']
  obtain ⟨_,he⟩ := CutoffIncrements.window hy hZ hz ht hT hD hm hp'' le_rfl hr' hh
  exact he.cauchy (zero_lt_one.trans_le hq) (by push_cast; linarith)

end Kawasaki.Wick

