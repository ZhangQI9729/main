import Kawasaki.QvBound

/-! Hölder's inequality for the product term and a simultaneous envelope for the two Hermite corrections. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
open Chaos
variable {B D r a b q : ℝ} {u v : Grid N → ℝ} {p : ℕ}
    (h : Chain (K.auxStationary β hQ m hm hp) μ X)

theorem twice_holder (q : ℝ) :
    (ENNReal.ofReal (2*q)).HolderTriple (ENNReal.ofReal (2*q)) (ENNReal.ofReal q) := by
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  constructor
  rw [ENNReal.mul_inv (Or.inl (by norm_num : (2:ℝ≥0∞) ≠ 0)) (Or.inl (by finiteness)),
    ← two_mul,← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by finiteness),_root_.one_mul]

omit [IsProbabilityMeasure μ] in
theorem held_prod {U V : Ω → ℝ} {a b : ℝ≥0∞} [a.HolderTriple a b]
    (hi : MemLp U a μ) (hj : MemLp V a μ) :
    MemLp (U*V) b μ ∧ lpNorm (U*V) b μ ≤ lpNorm U a μ * lpNorm V a μ := by
  have he : MemLp (U*V) b μ := hj.mul hi
  refine ⟨he,?_⟩
  rw [← toReal_eLpNorm he.aestronglyMeasurable,← toReal_eLpNorm hi.aestronglyMeasurable,
    ← toReal_eLpNorm hj.aestronglyMeasurable,← ENNReal.toReal_mul]
  have hd := eLpNorm_smul_le_mul_eLpNorm (p := a) (q := a)
    (r := b) hj.aestronglyMeasurable hi.aestronglyMeasurable
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hi.2.ne hj.2.ne) hd

theorem fixed_lp (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ℝ) (hq : 0 < q) :
    lpNorm (fun _ : Ω => R) (ENNReal.ofReal q) μ = |R| := by
  rw [← size_eq_lp hq aestronglyMeasurable_const,pSize,integral_const,probReal_univ,
    one_smul,rpow_rpow_inv (abs_nonneg _) hq.ne']

def correctionCap (B δ W : ℝ) (U V : Ω → ℝ) :=
  V + ((3:ℝ) • (U * V) + (8*(B*δ)) • ((fun _ => B*W) + V))

omit mΩ in
theorem correction_cap {U V : Ω → ℝ} {w : Ω} {W u v s z : ℝ}
    (hb : 0 ≤ B) (hd : 0 ≤ δ) (hw : 0 ≤ W)
    (hu : |u| ≤ U w) (hv : |v| ≤ V w) (hs : s ≤ B*W)
    (hz : |z| ≤ 4*(B*δ)*(v+s)) :
    |v| ≤ correctionCap B δ W U V w ∧
    |3*u*v-2*z| ≤ correctionCap B δ W U V w := by
  have hU := (abs_nonneg _).trans hu
  have hV := (abs_nonneg _).trans hv
  simp only [correctionCap,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  constructor
  · exact hv.trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le hV
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hu hv (abs_nonneg _) hU)
    (by norm_num))
  have he := mul_le_mul_of_nonneg_left (add_le_add hs ((le_abs_self _).trans hv))
    (by positivity : 0 ≤ 4*(B*δ))
  linarith

variable {ρ : Plane → ℝ}
def hermiteCost (H : Cutoff ρ) (D r B c q : ℝ) :=
  qvCost H D r B c q + 3*noiseMaxPrice B (2*q)*qvCost H D r B c (2*q) +
    8*B*(B + qvCost H D r B c q)

end Kawasaki.Auxiliary

