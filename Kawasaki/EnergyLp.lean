import Kawasaki.EnergyMass

/-! The L⁸ convergence used in the martingale-solution definition
also controls the L² cost of a defect. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
variable {L : Type} [NormedAddCommGroup L] {F : ℕ → ℝ → L} {U V : ℝ → L}

theorem eight_pow (hU : MemLp U 8 (timeLaw T)) :
    Integrable (fun t => ‖U t‖^8) (timeLaw T) :=
  (show MemLp U (↑(8:ℕ)) (timeLaw T) by simpa using hU).integrable_norm_pow (by decide)

theorem two_pow (hU : MemLp U 8 (timeLaw T)) :
    Integrable (fun t => ‖U t‖^2) (timeLaw T) :=
  (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp (hU.mono_exponent (by norm_num))

local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩

theorem eight_dist (hU : MemLp U 8 (timeLaw T)) (hV : MemLp V 8 (timeLaw T)) :
    (∫ t, ‖U t - V t‖^8 ∂timeLaw T) = dist (hU.toLp U) (hV.toLp V)^8 := by
  have he := timeLp_dist (H := fun p : Unit × ℝ => U p.2) (G := fun p => V p.2)
    (w := ()) (by norm_num) hU hV
  rw [asTimeLp_eq hU,asTimeLp_eq hV] at he
  simpa using he.symm

theorem eight_norm (hU : MemLp U 8 (timeLaw T)) :
    (∫ t, ‖U t‖^8 ∂timeLaw T) = ‖hU.toLp U‖^8 := by
  simpa using eight_dist hU (MemLp.zero : MemLp (0 : ℝ → L) 8 (timeLaw T))

theorem eight_two (hU : MemLp U 8 (timeLaw T)) (hV : MemLp V 8 (timeLaw T)) :
    (∫ t, ‖U t - V t‖^2 ∂timeLaw T) ≤
      dist (hU.toLp U) (hV.toLp V)*timeCost T + dist (hU.toLp U) (hV.toLp V)^8 := by
  have ha := l8_l1 (X := fun p : Unit × ℝ => U p.2) (Y := fun p => V p.2) (w := ()) hU hV
  rw [asTimeLp_eq hU,asTimeLp_eq hV] at ha
  rw [← eight_dist hU hV]
  apply le_trans _ (add_le_add ha le_rfl)
  erw [← integral_add ((hU.sub hV).integrable (by norm_num)).norm (eight_pow (hU.sub hV))]
  apply integral_mono (two_pow (hU.sub hV))
    (((hU.sub hV).integrable (by norm_num)).norm.add (eight_pow (hU.sub hV)))
  intro t
  have hh := norm_nonneg (U t-V t)
  simp only [Pi.sub_apply,Pi.add_apply]
  rcases le_total ‖U t-V t‖ 1 with hl|hl
  · nlinarith [sq_nonneg (‖U t-V t‖^4)]
  exact (pow_le_pow_right₀ hl (by decide : 2 ≤ 8)).trans (le_add_of_nonneg_left hh)

theorem eight_limit (hF : ∀ j, MemLp (F j) 8 (timeLaw T)) (hV : MemLp V 8 (timeLaw T))
    (he : Tendsto (fun j => (hF j).toLp (F j)) atTop (𝓝 (hV.toLp V))) :
    Tendsto (fun j => ∫ t, ‖F j t‖^8 ∂timeLaw T) atTop (𝓝 (∫ t, ‖V t‖^8 ∂timeLaw T)) ∧
      Tendsto (fun j => ∫ t, ‖F j t-V t‖^2 ∂timeLaw T) atTop (𝓝 0) := by
  constructor
  · simp_rw [eight_norm hV,fun j => eight_norm (hF j)]
    exact he.norm.pow 8
  have ht := tendsto_iff_dist_tendsto_zero.mp he
  have hu := (ht.mul_const (timeCost T)).add (ht.pow 8)
  rw [zero_mul,zero_pow (by decide : 8 ≠ 0),add_zero] at hu
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun j => eight_two (hF j) hV) hu

end Kawasaki.Energy

