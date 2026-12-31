import Kawasaki.ConvolutionSobolev

/-! Itô isometry in a complex Fourier mode, including the zero mode. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate
variable {Y : ℝ → Ω → FourierL2} {u : ℝ} {k : Frequency}

omit [IsProbabilityMeasure P] in
theorem square (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (t : ℝ) (i : RealMode) :
    (∫ w, process ξ a d hν t w i ^ 2 ∂P) = weight (wickScale a d ν) i := by
  unfold process
  rw [random_second,LinearIsometry.norm_map,kernel_norm ha hd]

theorem pair_variance (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (t : ℝ) (k : HalfWave) :
    (∫ w, ‖pairValue (process ξ a d hν t w) k‖^2 ∂P) =
    (wickScale a d ν * omega k.val)⁻¹ := by
  have hi (b : Bool) := (all ξ ha hd hν (k,b) t 2 (by norm_num)).integrable_sq
  simp only [Energy.pair_norm]
  rw [integral_div,integral_add (hi false) (hi true),square ξ ha hd,square ξ ha hd]
  simp only [weight,rate]
  ring

theorem variance (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (t : ℝ) (k : Frequency) :
    (∫ w, ‖assemble 0 (process ξ a d hν t w) k‖^2 ∂P) = freeVariance (wickScale a d ν) k := by
  rcases frequency_cases k with rfl|hp|hp
  · simp [assemble_zero,freeVariance]
  · simp only [assemble_pos _ _ ⟨k,hp⟩,freeVariance,if_neg (HalfWave.nonzero ⟨k,hp⟩)]
    exact pair_variance ξ ha hd hν t ⟨k,hp⟩
  · have he (v : RealMode → ℝ) : assemble 0 v k = conj (pairValue v ⟨-k,hp⟩) := by
      simpa only [neg_neg] using assemble_neg 0 v ⟨-k,hp⟩
    have hk : k ≠ 0 := by simpa using (HalfWave.nonzero ⟨-k,hp⟩)
    simp only [he,Complex.norm_conj,freeVariance,if_neg hk]
    rw [pair_variance ξ ha hd,omega_len,omega_len]
    simp

theorem Spatial.second_mode (h : Spatial P (fun w t => process ξ a d hν t w) s Y) (ha : 0 < a) (hd : 0 < d)
    (t : ℝ) (k : Frequency) :
    (∫ w, ‖Y t w k‖^2 ∂P) = (1+omega k)^(-s)*freeVariance (wickScale a d ν) k := by
  rw [← variance ξ ha hd hν t,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.modes t] with w hw
  rw [hw,sobScaled_sq]
  rfl

end Kawasaki.Convolution

