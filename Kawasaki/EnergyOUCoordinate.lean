import Kawasaki.EnergyFixedMean
import Kawasaki.StableMarginal
import Kawasaki.EnergySolution

/-! OU dynamics in a single real Fourier coordinate, for an arbitrary fixed-mean energy initial condition. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A M T D C K L t : ℝ}
  {ht : 0 ≤ T} {X Y : Trajectory T} {p q : Phase} {i : RealMode} {n : ℕ}
  {w v : Noise T} {φ : ℕ → ℕ}
  {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m} {B : RealMode → ℝ → W → ℝ} {σ : ℝ} {G : ℝ → ℝ}

def ouCoord (ht : 0 ≤ T) (X : Trajectory T) (i : RealMode) (t : ℝ) :=
  amplitudes (unfoldPath ht X t) i

theorem ouCoord_cont (ht : 0 ≤ T) (X : Trajectory T) (i : RealMode) :
    Continuous (ouCoord ht X i) :=
  ((continuous_apply i).comp amplitudes_cont).comp (unfold_cont ht X)

theorem Solves.ou (h : Solves ht ρ M D ν A 0 φ p w X) (i : RealMode)
    (he : ∀ l : Window T, w i l = G l) :
    OU.Equation (ouCoord ht X i) G (OU.damping ν A i) T := by
  intro t ht'
  have he' : (fun t => linearPart ν A i (unfoldPath ht X t)) =
      fun t => -OU.damping ν A i * ouCoord ht X i t := by
    funext t
    unfold ouCoord OU.damping linearPart
    ring
  have hx := h.equation i ⟨t,ht'⟩
  rw [weakNoise,he,zero_mul,zero_mul,add_zero,he',integral_const_mul] at hx
  rw [← show _ = G t from hx,intervalIntegral.integral_of_le ht'.1]
  have ha : ouCoord ht X i t = amplitudes (X ⟨t,ht'⟩) i := by rw [ouCoord,unfold_at ht X ht']
  have hb : ouCoord ht X i 0 = amplitudes (X ⟨0,le_rfl,ht⟩) i := by
    rw [ouCoord,unfold_at ht X (left_mem_Icc.mpr ht)]
  rw [ha,hb,neg_mul,sub_neg_eq_add]

theorem Solves.convolution (h : Solves ht ρ M D ν A 0 φ p w X) (i : RealMode)
    (he : ∀ l : Window T, w i l = G l) :
    Tendsto (OU.convolution G (OU.damping ν A i) T) atTop
      (𝓝 (amplitudes (X ⟨T,ht,le_rfl⟩) i - OU.kernel (OU.damping ν A i) T 0 * amplitudes p i)) := by
  have hh := (h.ou i he).recover (ouCoord_cont ht X i) (right_mem_Icc.mpr ht)
  unfold ouCoord at hh
  rwa [unfold_at ht X (right_mem_Icc.mpr ht),unfold_at ht X (left_mem_Icc.mpr ht),h.start] at hh

end Kawasaki.Energy

