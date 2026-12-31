import Kawasaki.DistributionBorel

/-! The negative Hölder spaces map continuously into the weak distribution space. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
namespace TorusDist

variable {ρ : Plane → ℝ} {s : ℝ} (H : Cutoff ρ) (hs : 0 ≤ s)

include hs in
theorem coeff_box (R : ℝ) :
    ∃ n, ∀ v : Little H (-s), ‖v‖ ≤ R → coeff H (-s) v ∈ modeBox n := by
  obtain ⟨n,hn⟩ := exists_nat_ge (max s (2*2^s*R))
  obtain ⟨hs',hR⟩ := max_le_iff.mp hn
  refine ⟨n,fun v hv k => ?_⟩
  have hk := freqLen_nonneg k
  apply ((little_bound H _ v).growth H hs k).trans
  rw [show 2 * (2^s * (1+freqLen k)^s * ‖v‖) = (2*2^s*‖v‖)*(1+freqLen k)^s by ring]
  apply mul_le_mul ((mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2*2^s)).trans hR)
    _ (by positivity) (by positivity)
  simpa only [rpow_natCast] using Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ 1+freqLen k by linarith) hs'

def fromLittle (s : ℝ) := fromModes ∘ coeff H (-s)

include hs in
theorem modes_little (v : Little H (-s)) :
    (fromLittle H s v).modes = coeff H (-s) v := by
  obtain ⟨n,hn⟩ := coeff_box H hs ‖v‖
  exact modes_from ⟨n,hn v le_rfl⟩

include hs in
theorem little_cont : Continuous (fromLittle H s) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  obtain ⟨n,hn⟩ := coeff_box H hs (‖v‖+1)
  have he : ContinuousOn (fromLittle H s) {w | ‖w‖ < ‖v‖+1} :=
    (from_cont n).comp (continuous_pi (coeff_cont H _)).continuousOn
      (fun w hw => hn w (le_of_lt hw))
  exact he.continuousAt (isOpen_lt continuous_norm continuous_const |>.mem_nhds
    (lt_add_one ‖v‖))

def grid {N : ℕ} (K : Kac (Grid N)) (d b : ℝ) := fromModes ∘ gridSpectrum K d b

theorem modes_grid {N : ℕ} (K : Kac (Grid N)) (d b : ℝ) (σ : Config (Grid N)) :
    (grid K d b σ).modes = gridSpectrum K d b σ := by
  obtain ⟨ρ,H⟩ := smooth_cutoff_exists
  simpa only [grid,fromLittle,Function.comp_apply,gridSpectrum,extendField_fourier] using
    modes_little H zero_le_one (extendField H (-(1:ℝ)) (K.gridX d b σ))

end TorusDist

end Kawasaki

