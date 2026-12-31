import Kawasaki.ConvolutionProcess
import Kawasaki.TimeGridModification
import Kawasaki.WickTimeIncrements

/-! One continuous spectrum-valued realization of the stationary convolution on an arbitrary finite interval. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}

theorem all (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (i : RealMode) (t : ℝ) : AllLp P (fun w => process ξ a d hν t w i) :=
  fun p hp => (Quadratic.allLp _ i p hp).comp_measurePreserving (marginal ξ ha hd hν t)

theorem coordinate (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (hT : 0 < T) (i : RealMode) :
    ∃ Y : Ω → C(Window T,ℝ), StronglyMeasurable Y ∧
      ∀ t, ∀ᵐ w ∂P, Y w t = process ξ a d hν t.val w i := by
  let X (t : Window T) (w : Ω) := process ξ a d hν t.val w i
  have h : TimeGrid.Control P X 3 ((2*((3:ℕ):ℝ)*(1/(a*d^2)*rate i))^3) := by
    have hi := rate_pos i
    refine ⟨le_rfl,by positivity,fun s t hst => ⟨?_,moment ξ ha hd hν hst i 3⟩⟩
    exact TimeGrid.norm_int ((all ξ ha hd hν i _).sub (all ξ ha hd hν i _)) _
  exact h.modification hT (fun _ => (Lp.stronglyMeasurable _).measurable)

def join (M : ℝ) (Y : RealMode → C(Window T,ℝ)) : C(Window T,Spectrum) :=
  ⟨fun t => assemble M (fun i => Y i t),assemble_cont.comp
    (continuous_const.prodMk (continuous_pi fun i => (Y i).continuous))⟩

theorem join_cont (M : ℝ) :
    Continuous (join (T := T) M) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact assemble_cont.comp (continuous_const.prodMk (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).eval continuous_snd))

structure Realization (ξ : Isonormal P SpaceTime) (a d M : ℝ) (hν : 0 < ν)
    (Z : Ω → C(Window T,Spectrum)) : Prop where
  measurable : StronglyMeasurable Z
  at_time : ∀ t, ∀ᵐ w ∂P, Z w t = assemble M (process ξ a d hν t.val w)
  real : ∀ w t, RealSpectrum (Z w t)
  mean : ∀ w t, Z w t 0 = M

theorem realize (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (M : ℝ) (hT : 0 < T) :
    ∃ Z : Ω → C(Window T,Spectrum), Realization ξ a d M hν Z := by
  letI : MeasurableSpace C(Window T,ℝ) := borel _
  letI : BorelSpace C(Window T,ℝ) := ⟨rfl⟩
  choose Y hm he using coordinate ξ ha hd hν hT
  have hm' : Measurable (fun w i => Y i w) := measurable_pi_lambda _ fun i => (hm i).measurable
  refine ⟨fun w => join M (fun i => Y i w),
    (join_cont M).comp_stronglyMeasurable hm'.stronglyMeasurable,?_,
    fun _ _ => assemble_real _ _,fun _ _ => assemble_zero _ _⟩
  intro t
  filter_upwards [ae_all_iff.mpr (fun i => he i t)] with w hw
  exact congrArg (assemble (M:ℂ)) (funext hw)

end Kawasaki.Convolution

