import Kawasaki.PointBound
import Kawasaki.RandomSampling

/-! Dyadic moment summation on the continuous extension. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → Grid N → ℝ} {s : ℝ}

def sampleCost (p J : ℕ) := (2:ℝ)^(2*p) * (24*J+1)^2 * (2:ℝ)^(2*p) * 2

def besovCost (s : ℝ) (p J : ℕ) :=
  sampleCost p J * ∑' j, dyadicWeight (-s*(2*p:ℕ)+4) j

theorem sampleCost_pos (p J : ℕ) : 0 < sampleCost p J := by unfold sampleCost; positivity
theorem besovCost_pos (h : 4 < s*(2*p:ℕ)) (J : ℕ) : 0 < besovCost s p J :=
  mul_pos (sampleCost_pos _ _) (weight_tsum_pos (by linarith))

theorem ext_cont (H : Cutoff ρ) (s : ℝ) (N : ℕ) :
    Continuous (extendField (N := N) H s) := by
  have hc (k : Frequency) : Continuous (fun f : Grid N → ℝ =>
      fourierT (extension (fun x => (f x:ℂ))) k) := by
    simp_rw [extension_coeff]
    by_cases hk : k ∈ freqBox N
    · simp only [if_pos hk,dft,rawFT]; fun_prop
    · simp only [if_neg hk]; exact continuous_const
  unfold extendField encode
  exact continuous_finset_sum _ fun k _ => (hc k).smul continuous_const

omit [IsProbabilityMeasure P] in
theorem PointBound.block (h : PointBound P ρ F p R) (H : Cutoff ρ) (hf : Measurable F)
    (hJ : SamplingAt J) (hp : 0 < p) (hR : 0 ≤ R) (j : ℕ) :
    Integrable (fun z => ‖tile ρ j (F z)‖^(2*p)) P ∧
    (∫ z, ‖tile ρ j (F z)‖^(2*p) ∂P) ≤ sampleCost p J * R * dyadicWeight 4 j := by
  have hn : 0 < ((2*p:ℕ):ℝ) := by positivity
  have ht := hJ.moment (f := fun z => tile ρ j (F z)) hn
    ((tile_cont _ _ _).norm.measurable.comp hf)
    (Eventually.of_forall fun z => tile_support H _ _)
    (by simpa only [Real.rpow_natCast] using fun v => (h.point H hf j v).1)
    (B := 2^(2*p)*(R+R)*dyadicWeight 2 j)
    (by simpa only [Real.rpow_natCast] using fun v => (h.point H hf j v).2)
  simp only [Real.rpow_natCast] at ht
  refine ⟨ht.1,ht.2.trans ?_⟩
  have hw := weight_pos 2 j
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sample_count J j)
    (by positivity : 0 ≤ (2:ℝ)^(2*p))) (by positivity)).trans_eq
  rw [sampleCost,show (4:ℝ) = 2+2 from by norm_num,weight_add]
  ring

omit [IsProbabilityMeasure P] in
theorem PointBound.besov (h : PointBound P ρ F p R) (H : Cutoff ρ) (hf : Measurable F)
    (hJ : SamplingAt J) (hp : 0 < p) (hR : 0 ≤ R) (hs : 4 < s*(2*p:ℕ)) :
    Integrable (fun z => ‖extendField H (-s) (F z)‖^(2*p)) P ∧
    (∫ z, ‖extendField H (-s) (F z)‖^(2*p) ∂P) ≤ besovCost s p J * R := by
  let Z (j : ℕ) (z : Ω) := dyadicWeight (-s) j ^ (2*p) * ‖tile ρ j (F z)‖^(2*p)
  let S := range (gridTop N+7)
  have hi (j : ℕ) (_ : j ∈ S) : Integrable (Z j) P :=
    (h.block H hf hJ hp hR j).1.const_mul _
  have hl := integrable_finset_sum _ hi
  have he (z : Ω) : ‖extendField H (-s) (F z)‖^(2*p) ≤ ∑ j ∈ S, Z j z := by
    simpa only [Refresh.piece,div_one] using Refresh.little_sum H s 1 (F z) (2*p)
  have hL : Integrable (fun z => ‖extendField H (-s) (F z)‖^(2*p)) P :=
    hl.mono' (((ext_cont H (-s) N).norm.measurable.comp hf).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖extendField H (-s) (F z)‖^(2*p))]
        exact he z)
  refine ⟨hL,(integral_mono hL hl he).trans ?_⟩
  rw [integral_finset_sum _ hi,besovCost]
  have ht := (weight_summable (show -s*(2*p:ℕ)+4 < 0 by linarith)).sum_le_tsum S
    (fun _ _ => (weight_pos _ _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (sampleCost_pos p J).le) hR)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro j _
  unfold Z
  rw [integral_const_mul,weight_add,← weight_power,Real.rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (h.block H hf hJ hp hR j).2
    (pow_nonneg (weight_pos _ _).le _)).trans_eq
  ring

end Kawasaki.Chaos
