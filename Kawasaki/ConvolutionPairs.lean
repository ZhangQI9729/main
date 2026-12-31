import Kawasaki.ConvolutionPaths
import Kawasaki.EnergySpectrum

/-! Real-coordinate bounds imply Fourier bounds with the same time exponent. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate

theorem Realization.marginals (h : Realization ξ a d M hν Z) (ha : 0 < a) (hd : 0 < d) :
    Wick.Marginals P Z M (wickScale a d ν) := by
  intro t
  refine ⟨((continuous_eval_const t).comp_stronglyMeasurable h.measurable).measurable,?_⟩
  exact (Measure.map_congr (h.at_time t)).trans (spectrum_law ξ ha hd hν M t.val).map_eq

theorem pair_change (u v : RealMode → ℝ) (k : HalfWave) (p : ℕ) :
    ‖pairValue u k - pairValue v k‖^(2*p) ≤
    ‖u (k,false) - v (k,false)‖^(2*p) + ‖u (k,true) - v (k,true)‖^(2*p) := by
  have he : pairValue u k - pairValue v k = pairValue (u-v) k := by
    simp only [pairValue,Pi.sub_apply,sub_div,Complex.ofReal_sub]
    ring
  rw [he,pow_mul,Energy.pair_norm,pow_mul,pow_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,Pi.sub_apply,Pi.sub_apply]
  rcases le_total ((u (k,false)-v (k,false))^2) ((u (k,true)-v (k,true))^2) with h|h
  · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

theorem pair_moment (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (hst : s ≤ t) (k : HalfWave) (p : ℕ) :
    (∫ w, ‖pairValue (process ξ a d hν t w) k - pairValue (process ξ a d hν s w) k‖^(2*p) ∂P)
      ≤ 2*(2*(p:ℝ)*(1/(a*d^2)*omega k.val))^p * (t-s)^p := by
  have hi (b : Bool) := TimeGrid.norm_int
    ((all ξ ha hd hν (k,b) t).sub (all ξ ha hd hν (k,b) s)) (2*p)
  have hj (u : ℝ) : AllLp P (fun w => pairValue (process ξ a d hν u w) k) :=
    fun q hq => (Chaos.pair_lp _ k q hq).comp_measurePreserving (marginal ξ ha hd hν u)
  refine (integral_mono (TimeGrid.norm_int ((hj t).sub (hj s)) (2*p))
    ((hi false).add (hi true)) (fun w => pair_change _ _ k p)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi false) (hi true)]
  conv_rhs => rw [two_mul,add_mul]
  exact add_le_add (moment ξ ha hd hν hst (k,false) p) (moment ξ ha hd hν hst (k,true) p)

end Kawasaki.Convolution

