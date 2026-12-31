import Kawasaki.MildKernel

/-! A single enlarged smooth annulus covers every nonzero frequency of a dyadic block, including block zero. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

def ringCut (ρ : Plane → ℝ) (x : Plane) := ρ x * (1-ρ (8 • x))

def radialRate (x : Plane) := 4*π^2*(x.1^2+x.2^2)

def ringRate (x : Plane) := radialRate x ^ 2 - 1/32

def ringSymbol (ρ : Plane → ℝ) (m : ℕ) (x : Plane) := ringCut ρ x * radialRate x ^ m

theorem ring_gap (h : Cutoff ρ) (m : ℕ) : GapSymbol (ringSymbol ρ m) ringRate := by
  have hs : ContDiff ℝ ∞ radialRate := by unfold radialRate; fun_prop
  have hr : ContDiff ℝ ∞ (ringCut ρ) :=
    h.smooth.mul (contDiff_const.sub (h.smooth.comp (by fun_prop : ContDiff ℝ ∞
      (fun x : Plane => 8 • x))))
  refine ⟨hr.mul (hs.pow _),(hs.pow _).sub contDiff_const,
    fun x hx => h.box x (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),?_⟩
  intro x hx
  have hl : 1 < (8 • x : Plane).1^2+(8 • x : Plane).2^2 := by
    by_contra! ht
    exact hx (by rw [ringSymbol,ringCut,h.inside _ ht,sub_self,mul_zero,zero_mul])
  norm_num [Prod.smul_fst,Prod.smul_snd] at hl
  have hp : (1:ℝ)/4 ≤ radialRate x := by
    unfold radialRate
    have hk : (2:ℝ)^2 ≤ π^2 := pow_le_pow_left₀ (by norm_num) Real.two_le_pi _
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk
      (by norm_num : (0:ℝ) ≤ 4)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    linarith
  unfold ringRate
  linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 1/4 by norm_num) hp 2]

theorem ring_one (h : Cutoff ρ) (hk : k ≠ 0) (hb : band ρ j k ≠ 0) :
    ringCut ρ (samplePoint (2*width j)⁻¹ k) = 1 := by
  have hw := width_pos j
  have hl : width j ≤ 2*freqLen k := by
    cases j with
    | zero => simp only [width,pow_zero]; linarith [unit_frequency hk]
    | succ n =>
      have ht : (2:ℝ)^n < freqLen k := lt_of_not_ge (fun h' => hb (h.band_lower h'))
      unfold width; rw [pow_succ]; linarith
  have hu : freqLen k ≤ 2*width j := le_of_not_ge (fun h' => hb (h.band_upper h'))
  let x := samplePoint (2*width j)⁻¹ k
  have he : x.1^2+x.2^2 = ((2*width j)⁻¹*freqLen k)^2 :=
    (sample_sq _ _).trans (mul_pow _ _ _).symm
  have hi : ρ x = 1 := h.inside _ (by
    rw [he]
    exact pow_le_one₀ (mul_nonneg (by positivity) (freqLen_nonneg _))
      ((inv_mul_le_iff₀ (by positivity)).mpr (by simpa using hu)))
  have ho : ρ (8 • x) = 0 := by
    apply h.outside
    have hh : 1/4 ≤ (2*width j)⁻¹*freqLen k :=
      (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)
    have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hh 2
    rw [← he] at hh'
    norm_num [Prod.smul_fst,Prod.smul_snd]
    linarith
  change ringCut ρ x = _
  rw [ringCut,hi,ho,sub_zero,one_mul]

end Kawasaki.Comparison

