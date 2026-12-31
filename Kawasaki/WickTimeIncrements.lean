import Kawasaki.WickTimeTerm
import Kawasaki.IntegratedPower

/-! From scalar Fourier increments to convergence of both cutoff families in the uniform time norm. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}
variable {E V : Type} [NormedAddCommGroup E] [NormedAddCommGroup V]
  {F : Ω → E} {G : Ω → V} {q j J n : ℕ} {A B C t : ℝ}

omit [IsProbabilityMeasure P] in
theorem Marginals.real (hz : Marginals P Z M D) (t : Window T) :
    ∀ᵐ w ∂P, RealSpectrum (Z w t) :=
  (hz t).quasiMeasurePreserving.ae (reference_real M D)

theorem pair_change (H : Cutoff ρ) (r : ProductRule 1 (-s) C) (D : ℝ) (m : ℕ)
    {u z : Spectrum} (hu : RealSpectrum u) (hz : RealSpectrum z)
    (e : Bool) (y : ℕ → ℝ) (b : Bool) (J : ℕ) :
    ‖Chaos.radiusPair H (-s) D m e y b J u - Chaos.radiusPair H (-s) D m e y b J z‖ ≤
      ∑ i ∈ range m, changeTerm H C s D m i e y b J u z := by
  cases b
  · simpa only [changeTerm,Chaos.radiusPair,Bool.false_eq_true,if_false,Chaos.powerAt_nat]
      using power_change H r D m hu hz false (J:ℝ)
  exact power_change H r D m hu hz e (y J)

theorem ModeIncrements.cutoffs (hz : Marginals P Z M D) (h : ModeIncrements P Z)
    (H : Cutoff ρ) (hs : 0 < s) (hs' : s < 1) (hD : 0 < D) (hT : 0 < T) (hm : m ≤ 4)
    (e : Bool) {y : ℕ → ℝ} (hy : Chaos.unitRadii y) :
    CutoffIncrements P H s D m Z (10*m) e y := by
  intro p hp
  obtain ⟨C,r⟩ := mixed_rule hs hs'
  choose! R hR hu using fun i (hi : i ∈ range m) =>
    h.term hz H C hs hD hT (show 0 < p by omega) hm hi e hy
  refine ⟨((range m).card:ℝ)^(2*p)*(∑ i ∈ range m, R i),
    mul_nonneg (by positivity) (sum_nonneg hR),?_⟩
  intro n b J hJ v t hvt
  refine (aggregate (u := fun i w => changeTerm H C s D m i e y b J (Z w t) (Z w v))
    (range m) (by omega : 0 < 2*p) ((hz.pair_power_lp H (-s) m e y b J t).sub
      (hz.pair_power_lp H (-s) m e y b J v)) (fun i _ => changeTerm_lp hz H C s m i e y b J v t)
    (fun i _ w => mul_nonneg (change_nn H r m i) (by positivity))
    (((hz.real t).and (hz.real v)).mono fun w hw => pair_change H r D m hw.1 hw.2 e y b J)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => hu i hi n b J hJ v t hvt))
    (by positivity : 0 ≤ ((range m).card:ℝ)^(2*p))).trans ?_
  rw [← sum_mul,← sum_mul]
  exact le_of_eq (by ring)

theorem ModeIncrements.path_wick (hZ : StronglyMeasurable Z) (hz : Marginals P Z M D)
    (h : ModeIncrements P Z) (H : Cutoff ρ) (hs : 0 < s) (hs' : s < 1) (hD : 0 < D)
    (hT : 0 < T) (hm : m ≤ 4) : ∃ F, PathWick P H s D m Z F :=
  CutoffIncrements.limit hZ hz (fun e _ hy => h.cutoffs hz H hs hs' hD hT hm e hy) hT hD hm hs

end Kawasaki.Wick

