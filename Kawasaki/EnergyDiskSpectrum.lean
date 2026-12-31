import Kawasaki.EnergySharpPhase

/-! The real sharp projection agrees exactly with the Fourier disk multiplier, including the constant mode. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

theorem disk_spectrum (n : ℕ) (M : ℝ) (p : Phase) :
    spectrum M (diskPhase n p) = fun k => if freqLen k ≤ n then spectrum M p k else 0 := by
  let u : Spectrum := fun k => if freqLen k ≤ n then spectrum M p k else 0
  have hu : RealSpectrum u := by
    intro k
    simp only [u,freqLen_neg,spectrum_real M p k]
    split <;> simp
  have hm : u 0 = M := by simp [u,spectrum_mean]
  have hj : read u = amplitudes (diskPhase n p) := by
    funext i
    by_cases hi : i ∈ cut n
    · have ha := congrFun (spectrum_read M p) i
      simp only [RealMode.read,u,freqLen_neg,if_pos (mem_cut.mp hi)]
      unfold RealMode.read at ha
      rw [ha,amplitudes,amplitudes,diskPhase_keep hi]
    · simp [RealMode.read,u,mem_cut.not.mp hi,amplitudes,diskPhase_band n p i hi]
  exact (show spectrum M (diskPhase n p) = assemble (u 0) (read u) by
    rw [hm,hj]; rfl).trans (assemble_read hu)

theorem InBand.off (h : InBand n p) (M : ℝ) (hk : ¬freqLen k ≤ n) : spectrum M p k = 0 := by
  have hh := congrFun (disk_spectrum n M p) k
  rw [h.disk_eq,if_neg hk] at hh
  exact hh

theorem sharp_fourier (ρ : Plane → ℝ) (n : ℕ) (M : ℝ) (p : Phase) :
    fourierT (Chaos.truncation ρ true n (spectrum M p)) = spectrum M (diskPhase n p) := by
  rw [disk_spectrum]
  funext k
  rw [Chaos.truncation,Chaos.project,fourierT_sum]
  by_cases hi : freqLen k ≤ n
  · have hs := freqBox_mono (show n ≤ 2*n by omega) (mem_freqBox.mpr (inBox_of_freqLen hi))
    simp [hs,Chaos.mask,hi]
  simp [hi,Chaos.mask]

theorem InBand.cutSpec (hp : InBand n p) (H : Cutoff ρ) (hm : 0 < m) (hl : n ≤ m)
    (M : ℝ) : cutSpectrum ρ m (spectrum M p) = spectrum M p := by
  funext k
  rw [cutSpectrum]
  by_cases hk : freqLen k ≤ n
  · rw [H.one (by positivity : 0 < (m:ℝ)) (hk.trans (by exact_mod_cast hl)),Complex.ofReal_one,one_mul]
  rw [hp.off M hk,mul_zero]

theorem InBand.lowPass (hp : InBand n p) (H : Cutoff ρ) (hm : 0 < m) (hl : n ≤ m)
    (M : ℝ) : fourierT (Kawasaki.lowPass ρ m (spectrum M p)) = spectrum M p := by
  refine Eq.trans ?_ (hp.cutSpec H hm hl M)
  funext k
  rw [Kawasaki.lowPass,fourierT_sum]
  split
  · rfl
  exact (H.cut_covers (by positivity : 0 < (m:ℝ)) _ _ (by assumption)).symm

end Kawasaki.Energy

