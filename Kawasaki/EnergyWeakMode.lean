import Kawasaki.EnergyRenormalized

/-! The integrated real Fourier equation, including the initial instant. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}


def linearPart (ν A : ℝ) (i : RealMode) (x : Phase) :=
  -ν*rate i^2*amplitudes x i + A*rate i*amplitudes x i

theorem linearPart_cont (ν A : ℝ) (i : RealMode) : Continuous (linearPart ν A i) := by
  have hc := (continuous_apply i).comp amplitudes_cont
  exact (continuous_const.mul hc).add (continuous_const.mul hc)

def weakNoise (ht : 0 ≤ T) (ν A χ : ℝ) (i : RealMode) (s : Window T) (X : Trajectory T)
    (U : Lp ℝ 1 (timeLaw T)) :=
  amplitudes (X s) i - amplitudes (X ⟨0,le_rfl,ht⟩) i -
    (∫ t, linearPart ν A i (unfoldPath ht X t) ∂timeLaw s) +
    χ*rate i*(∫ t, U t ∂timeLaw s)

theorem weakNoise_cont (ht : 0 ≤ T) (ν A χ : ℝ) (i : RealMode) (s : Window T) :
    Continuous (Function.uncurry (weakNoise ht ν A χ i s)) := by
  have he (r : Window T) : Continuous
      (fun z : Trajectory T × Lp ℝ 1 (timeLaw T) => amplitudes (z.1 r) i) :=
    ((continuous_apply i).comp (amplitudes_cont.comp (continuous_eval_const r))).comp continuous_fst
  exact (((he s).sub (he ⟨0,le_rfl,ht⟩)).sub
    ((integrate_cont ht (linearPart_cont ν A i) s).comp continuous_fst)).add
      (continuous_const.mul ((l1_prefix s.property.2).comp continuous_snd))

theorem weakNoise_obs {P Q : ℝ → Rough H} {X : Trajectory T}
    (ht : 0 ≤ T) (h : Ready M D χ T φ P Q) (he : ∀ r, unfoldPath ht X r = loc (P r))
    (ν A : ℝ) (i : RealMode) (s : Window T) :
    weakNoise ht ν A χ i s X ((h.mode_int i).toL1 _) = obs ν A χ i P Q s := by
  have hh (r) : amplitudes (unfoldPath ht X r) i = Comparison.mode i (P r) := by
    rw [he,loc_mode]; rfl
  have ha (r : Window T) : amplitudes (X r) i = Comparison.mode i (P r) := by
    rw [← unfold_eq ht X r,hh]
  have hb (r) : velocity ν A χ i (P r) (Q r) =
      linearPart ν A i (unfoldPath ht X r) - χ*rate i*Comparison.mode i (Q r) := by
    rw [linearPart,hh,velocity_mode]
  rw [weakNoise,obs,ha,ha,intervalIntegral.integral_of_le s.property.1,
    packed_prefix s.property.2]
  simp_rw [hb]
  erw [integral_sub (time_int ((linearPart_cont ν A i).comp (unfold_cont ht X)) s)
    (((h.mode_int i).mono_measure (time_le s.property.2)).const_mul _),integral_const_mul]
  simp only [Function.comp_apply]
  ring

end Kawasaki.Energy

