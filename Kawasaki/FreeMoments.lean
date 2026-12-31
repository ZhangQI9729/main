import Kawasaki.FreeProjection

/-! Finiteness at fixed cutoff for every exponent and convergence
of the Fourier coordinates of the degree-one approximants. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

theorem complex_coordinate (u : RealMode → ℝ) (i : RealMode) :
    AllLp (Quadratic.product u) (fun x => (x i:ℂ)) :=
  (Quadratic.allLp u i).mono (by
    exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable)
    (C := 1) (fun x => by simp)

theorem pair_lp (u : RealMode → ℝ) (k : HalfWave) :
    AllLp (Quadratic.product u) (fun x => pairValue x k) := by
  have he (b : Bool) : AllLp (Quadratic.product u) (fun x => (↑(x (k,b)/√2) : ℂ)) := by
    simp only [div_eq_mul_inv,Complex.ofReal_mul]
    exact (complex_coordinate u _).mul (AllLp.const _)
  exact (he false).sub ((he true).mul (AllLp.const _))

theorem assemble_lp (u : RealMode → ℝ) (M : ℝ) (k : Frequency) :
    AllLp (Quadratic.product u) (fun x => assemble M x k) := by
  rcases frequency_cases k with rfl|hp|hp
  · simp_rw [assemble_zero]; exact AllLp.const _
  · simp_rw [assemble_pos _ _ ⟨_,hp⟩]; exact pair_lp _ _
  · have he (x : RealMode → ℝ) : assemble M x k = conj (pairValue x ⟨-k,hp⟩) := by
      simpa only [neg_neg] using assemble_neg (M:ℂ) x ⟨-k,hp⟩
    simp_rw [he]
    exact (pair_lp u ⟨-k,hp⟩).mono
      (Complex.continuous_conj.comp (pairValue_cont _)).aestronglyMeasurable
      (C := 1) fun x => by simp

theorem free_coordinate (M D : ℝ) (k : Frequency) :
    AllLp (Wick.reference M D) (fun x => x k) := by
  intro p hp
  exact (memLp_map_measure_iff (measurable_pi_apply k).aestronglyMeasurable
    (OU.assemble_meas M).aemeasurable).mpr (assemble_lp _ _ _ p hp)

theorem power_lp (H : Cutoff ρ) (M s D : ℝ) (m : ℕ) (sharp : Bool) (J : ℕ) :
    AllLp (Wick.reference M D) (power H s D m sharp J) := by
  have hf : AllLp (Wick.reference M D) (truncation ρ sharp J) := by
    unfold truncation project trigSum
    exact AllLp.finset _ fun k _ => ((AllLp.const (mask ρ sharp J k : ℂ)).mul
      (free_coordinate M D k)).smul (AllLp.const (charT k))
  have hg : AllLp (Wick.reference M D) (wickPoly ρ D m sharp J) :=
    hf.hermiteT _ _
  have hc (k : Frequency) : AllLp (Wick.reference M D)
      (fun z => fourierT (wickPoly ρ D m sharp J z) k) := by
    have hm := (fourierT_cont k).comp
      ((hermiteT_cont m (variance ρ D sharp J)).comp (project_cont (2*J) (mask ρ sharp J)))
    exact fun p hp => (hg p hp).mono hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => fourierT_le _ _)
  unfold power encode
  exact AllLp.finset _ fun k _ => (hc k).smul (AllLp.const _)

theorem first_limit (H : Cutoff ρ) (s D : ℝ) (sharp : Bool) (z : Spectrum) :
    Tendsto (fun J => Kawasaki.coeff H s (power H s D 1 sharp J z)) atTop (𝓝 z) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (freqLen k))] with J hj hk
  have hi := mem_freqBox.mpr (inBox_of_freqLen (N := J) hk)
  rw [power_coeff,wickPoly,hermiteT,truncation,project,fourierT_sum,
    if_pos (freqBox_mono (by omega : J ≤ 2*J) hi),(mask_pass H sharp hj).one k hk,
    Complex.ofReal_one,one_mul]

end Chaos
end Kawasaki
