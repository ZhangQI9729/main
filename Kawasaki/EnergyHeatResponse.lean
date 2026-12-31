import Kawasaki.EnergyLocalizedDerivative
import Kawasaki.EnergyMildMode

/-! The projected Ornstein–Uhlenbeck equation as a continuous linear function of its input. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

def heatSolve (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) :
    Trajectory T ≃L[ℝ] Trajectory T :=
  let L := ContinuousLinearMap.id ℝ (Trajectory T) - (timePrimitive ht).comp (heatAction ν n T)
  have hb : Function.Bijective L := primitive_bijective ht (heatAction ν n T)
    (norm_nonneg (linearBand ν n)) (fun X t => (linearBand ν n).le_opNorm (X t))
  (ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)).symm

theorem heatSolve_eq (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (X : Trajectory T) :
    heatSolve ht ν n X = X + timePrimitive ht (heatAction ν n T (heatSolve ht ν n X)) :=
  sub_eq_iff_eq_add.mp ((heatSolve ht ν n).symm_apply_apply X)

theorem heatSolve_band (ht : 0 ≤ T) (ν : ℝ) (h : ∀ t, InBand n (X t)) (s : Window T) :
    InBand n (heatSolve ht ν n X s) := by
  rw [heatSolve_eq ht ν n X]
  exact (h s).add (primitive_band ht (X := heatAction ν n T (heatSolve ht ν n X))
    (fun t => linearBand_band ν n (heatSolve ht ν n X t)) s)

def heatControl (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (X : Trajectory T) :=
  heatSolve ht ν n (timePrimitive ht X)

theorem heatControl_band (ht : 0 ≤ T) (ν : ℝ) (hx : ∀ s, InBand n (X s)) :
    ∀ s, InBand n (heatControl ht ν n X s) :=
  heatSolve_band ht ν (primitive_band ht hx)

theorem primitive_coord (ht : 0 ≤ T) (X : Trajectory T) (s : Window T) (i : RealMode) :
    timePrimitive ht X s i = ∫ t, unfoldPath ht X t i ∂timeLaw s := by
  rw [timePrimitive_apply]
  exact ((readCoord i).integral_comp_comm
    ((unfold_cont ht X).integrableOn_Icc.mono_set Ioc_subset_Icc_self)).symm

theorem linearBand_keep (ν : ℝ) (hi : i ∈ cut n) (p : Phase) :
    linearBand ν n p i = -ν*rate i^2*p i :=
  by
    apply mul_left_cancel₀ (sqrt_pos.mpr (rate_pos i)).ne'
    rw [← amplitudes,linearBand_mode ν hi,amplitudes]
    ring

theorem heatControl_mode (ht : 0 ≤ T) (ν : ℝ) (hi : i ∈ cut n) (X : Trajectory T)
    (s : Window T) : heatControl ht ν n X s i =
      ∫ r, relax (ν*rate i^2) s r * unfoldPath ht X r i ∂timeLaw s := by
  let Y := heatControl ht ν n X
  let F := X + heatAction ν n T Y
  have he : Y = timePrimitive ht F := by
    rw [show F = X + heatAction ν n T Y from rfl,map_add]
    exact heatSolve_eq ht ν n (timePrimitive ht X)
  have hz : unfoldPath ht Y 0 = 0 := by
    rw [he,unfold_at ht _ (left_mem_Icc.mpr ht),timePrimitive_zero]
  have hu : Changes T (fun r => unfoldPath ht Y r i) (fun r => unfoldPath ht F r i) := by
    refine ⟨time_int ((phase_eval i).comp (unfold_cont ht F)) T,fun r hr => ?_⟩
    rw [hz,show (0:Phase) i = 0 from rfl,zero_add,he,unfold_at ht _ hr]
    exact primitive_coord ht F ⟨r,hr⟩ i
  have hh := hu.duhamel (a := -1) (b := ν*rate i^2) (F := fun r => unfoldPath ht X r i)
    s.property (fun r => by
      change unfoldPath ht X r i + linearBand ν n (unfoldPath ht Y r) i = _
      rw [linearBand_keep _ hi]
      ring)
  rw [unfold_eq,hz,show (0:Phase) i = 0 from rfl,mul_zero,zero_sub,neg_mul,one_mul,neg_neg] at hh
  exact hh

end Kawasaki.Energy

