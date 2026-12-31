import Kawasaki.EnergyShortEquation

/-! A simultaneous bound for the supremum and both space-time energies with explicit constants. -/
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

def energyFactor (C ν A χ B T : ℝ) :=
  (1+4/ν+4/χ)*upper C ν A χ B T 1

theorem energyFactor_pos (ht : 0 ≤ T) (hn : 0 < ν) (hc : 0 < χ) (C A B : ℝ) :
    0 < energyFactor C ν A χ B T := by
  have hl := loadConst_nn hn C A χ B
  unfold energyFactor upper
  positivity

theorem upper_scale (hs : t ∈ Icc 0 T) (hn : 0 < ν) (A C B χ : ℝ)
    {V : ℝ} (hv : 0 ≤ V) :
    upper C ν A χ B t V ≤ upper C ν A χ B T 1 * (1 + V) := by
  have hk := loadRate_nn hn C A χ B
  have hl := loadConst_nn hn C A χ B
  have ht := hs.1.trans hs.2
  have ht' := hs.1
  unfold upper
  rw [mul_assoc]
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 hk))
    ?_ (by positivity) (exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_right hs.2 hl,
    mul_nonneg (mul_nonneg ht hl) hv]

theorem upper_conversion (ht : 0 ≤ T) (hn : 0 < ν) (hc : 0 < χ) {V G F : ℝ} (hv : 0 ≤ V)
    (hs : ∀ s, ‖X s‖^2 ≤ upper C ν A χ B T V)
    (hg : 0 ≤ G) (hf : 0 ≤ F)
    (he : ν/4*G + χ/4*F ≤ upper C ν A χ B T V)
    {R : ℝ} (hT : T ≤ R) :
    ‖X‖^2 + G + F ≤ energyFactor C ν A χ B R * (1+V) := by
  have hu := upper_scale (show T ∈ Icc 0 R from ⟨ht,hT⟩) hn A C B χ hv
  let L := upper C ν A χ B R 1 * (1+V)
  have hL : 0 ≤ L := le_trans (by positivity : 0 ≤ ν/4*G + χ/4*F) (he.trans hu)
  have hy : ‖X‖ ≤ √L := (ContinuousMap.norm_le X (sqrt_nonneg _)).mpr fun s =>
    le_sqrt_of_sq_le ((hs s).trans hu)
  have ha : ‖X‖^2 ≤ L := (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans_eq (sq_sqrt hL)
  have hb : G ≤ 4/ν*L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn]
    have hh : ν/4*G + χ/4*F ≤ L := he.trans hu
    nlinarith
  have hd : F ≤ 4/χ*L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    have hh : ν/4*G + χ/4*F ≤ L := he.trans hu
    nlinarith
  rw [energyFactor,mul_assoc]
  exact (add_le_add (add_le_add ha hb) hd).trans_eq (by change _ = (1+4/ν+4/χ)*L; ring)

end Kawasaki.Energy

