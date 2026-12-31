import Kawasaki.EnergyIncrement

/-! The integrated energy is the full sharp sequence limit, not
just the limit along a chosen set of radii. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos RealMode
variable {ρ : Plane → ℝ} {D M s a d ν A χ r q : ℝ} {N m p J l n : ℕ}

variable {E : Spectrum → ℝ} {K : ℝ}

theorem EnergyLimit.probability (h : EnergyLimit M D m E) :
    TendstoInMeasure (reference M D) (sharpEnergy D m) atTop E :=
  tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (fun _ => (sharp_meas _ _ _).aestronglyMeasurable) h.1.aestronglyMeasurable h.2

theorem EnergyLimit.agrees {F : Spectrum → ℝ} (h : EnergyLimit M D m E)
    (h' : EnergyLimit M D m F) : E =ᵐ[reference M D] F :=
  tendstoInMeasure_ae_unique h.probability h'.probability

theorem Increment.cauchy (h : Increment M D m K) (hK : 0 < K)
    (H : Cutoff ρ) : MomentCauchy (reference M D) (sharpEnergy D m) := by
  intro q hq
  obtain ⟨p,hp⟩ := exists_nat_gt (q+2)
  have h₂ : 2 ≤ p := by exact_mod_cast (show (2:ℝ) ≤ p by linarith)
  have hp' : 0 < p := by omega
  have he : WindowEstimate (reference M D) (fun _ => sharpEnergy D m) (2*p)
      ((K*(p:ℝ)^4)^p) := by
    refine ⟨fun _ => sharp_lp H M D m,by omega,by positivity,?_⟩
    intro n _ i hi hi'
    simp only [Real.norm_eq_abs,(even_two_mul p).pow_abs]
    apply (h n i p hi hi' hp').trans
    rw [mul_pow,← mul_assoc]
    apply mul_le_mul
    · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
    · rw [show (4:ℝ)⁻¹ = (2⁻¹:ℝ)^2 by norm_num,← pow_mul,← pow_mul,Nat.mul_comm n]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right n h₂)
    · positivity
    · positivity
  intro ε hε
  obtain ⟨l,hl⟩ := he.cauchy (zero_lt_one.trans_le hq) (by push_cast; linarith) ε hε
  exact ⟨l,fun i hi j hj => hl i hi j hj false false⟩

theorem energy_exists (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) (hm : m ≤ 4) :
    ∃ E, EnergyLimit M D m E ∧ AllLp (reference M D) E := by
  obtain ⟨K,hK,h⟩ := uniform_increment H M hD hm
  have hc := h.cauchy hK H
  have hi := sharp_lp H M D m
  obtain ⟨E,he,u,hu,hl⟩ := borel_versions (fun _ : Unit => reference M D) _
    (sharp_meas D m) (fun _ => hc.probability hi)
  obtain ⟨hE,hc'⟩ := hc.limit (sharp_meas D m) hi he hu (hl ()).1
  refine ⟨E,⟨he,?_⟩,hE⟩
  have ht := (hc' 2 (by norm_num)).rpow_const (Or.inr (by norm_num : 0 ≤ (2:ℝ)⁻¹))
  rw [Real.zero_rpow (by norm_num : (2:ℝ)⁻¹ ≠ 0)] at ht
  have hh := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hh
  apply hh.congr
  intro n
  have hI : MemLp (sharpEnergy D m n - E) 2 (reference M D) :=
    (hi n _ (by finiteness)).sub (hE _ (by finiteness))
  rw [← ENNReal.ofReal_toReal hI.eLpNorm_ne_top,toReal_eLpNorm hI.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness) hI.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  rfl

end Kawasaki.Wick
