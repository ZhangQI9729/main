import Kawasaki.EnergyOUInnovation

/-! Explicit joint transition law on all real Fourier modes. -/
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

theorem Evolution.ou_law (E : Evolution H M D ν A 0 (1/(a*d^2)) T)
    (ha : 0 < a) (hd : 0 < d) (p : Phase) :
    (E.transition p).map amplitudes = (ouProduct a d ν A T).map (ouShift ν A T p) := by
  change (E.Q.map (E.finish p)).map _ = _
  rw [← E.ou_innovation ha hd,Measure.map_map amplitudes_cont.measurable (E.finish_meas p),
    Measure.map_map (ouShift_meas _ _ _ _) (ouInput_meas _ _ _)]
  exact Measure.map_congr (E.ou_path.mono fun _ h => h p)

theorem Evolution.ou_pair (E : Evolution H M D ν A 0 σ T) :
    ∀ᵐ w ∂E.Q, ∀ p q : Phase, ∀ i,
      (E.finish p w - E.finish q w) i = OU.kernel (OU.damping ν A i) T 0 * (p-q) i := by
  filter_upwards [E.ou_path] with w hw p q i
  have h₁ := congrFun (hw p) i
  have h₂ := congrFun (hw q) i
  unfold ouShift amplitudes at h₁ h₂
  change E.finish p w i - E.finish q w i = _ * (p i - q i)
  apply mul_left_cancel₀ (sqrt_pos.mpr (rate_pos i)).ne'
  rw [mul_sub,h₁,h₂]
  ring

end Kawasaki.Energy

