import Kawasaki.CommonWick

/-! A pointwise Lipschitz estimate on a ball in the positive
difference norm. The multiplier consists of L⁸ functions of time. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {P' : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : FieldVersions H W} {Y' : FieldVersions H W'} {U V U' V' : WickMap H}
    {T M d : ℝ} {φ : ℕ → ℕ} {r : ℕ}

abbrev roughOrder : ℝ := -(1/8)

def lower (H : Cutoff ρ) : Rough H → Little H (-1) :=
  weaken H (show (-1:ℝ) < -(1/8) by norm_num)

theorem lower_cont (H : Cutoff ρ) : Continuous (lower H) :=
  (lipschitz_weaken H _).continuous

theorem lower_coeff (x : Rough H) :
    coeff H (-1) (lower H x) = coeff H roughOrder x := coeff_weaken _ _ _

def dataSize (χ A : ℝ) (x y v v' : Rough H) := |χ| * ‖v-v'‖ + |A| * ‖x-y‖

def factor (H : Cutoff ρ) (C χ A R : ℝ) (u u' y : Rough H) :=
  |χ| * prodCost H C*(‖u‖ + ‖u'‖ + ‖u'‖ + prodCost H C*R*(H.smoothC*‖y‖)) + |A|

variable {x y u₁ u₂ v₁ v₂ : Rough H}

theorem cubic_limit (r₀ : ProductRule (1/4) roughOrder C) (hφ : StrictMono φ)
    (hx : AtPoint H D φ (lower H x) u₁ v₁) (hy : AtPoint H D φ (lower H y) u₂ v₂)
    (hd : BesovBound ρ (1/4) (coeff H roughOrder x - coeff H roughOrder y) B) :
    ‖v₁-v₂‖ ≤ prodCost H C*B*(‖u₁‖ + ‖u₂‖ + ‖u₂‖ + prodCost H C*B*(H.smoothC*‖y‖)) := by
  have hf := (hx.2.sub hy.2).norm
  have hg := (((hx.1.norm.add hy.1.norm).add hy.1.norm).add_const
    (prodCost H C*B*(H.smoothC*‖y‖))).const_mul (prodCost H C*B)
  refine le_of_tendsto_of_tendsto hf hg ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
  exact cubic_cut (x := lower H x) (y := lower H y) r₀ hn D
    (by rwa [lower_coeff,lower_coeff]) (by rw [lower_coeff]; exact little_bound _ _ _)

theorem point_bound (r₀ : ProductRule (1/4) roughOrder C) (hφ : StrictMono φ)
    (hx : AtPoint H D φ (lower H x) u₁ v₁) (hy : AtPoint H D φ (lower H y) u₂ v₂)
    (hd : BesovBound ρ (1/4) (coeff H roughOrder x - coeff H roughOrder y) B)
    (hr : B ≤ R) (χ A : ℝ) :
    dataSize χ A x y v₁ v₂ ≤ factor H C χ A R u₁ u₂ y * B := by
  have hc := prodCost_pos H r₀.pos
  have hb := hd.nonneg
  have hs := H.smoothC_pos
  have hl : ‖x-y‖ ≤ B := by
    apply little_of_bound
    rw [coeff_sub]
    exact hd.weaker (by norm_num)
  unfold dataSize factor
  apply (add_le_add (mul_le_mul_of_nonneg_left (cubic_limit r₀ hφ hx hy hd) (abs_nonneg χ))
    (mul_le_mul_of_nonneg_left hl (abs_nonneg A))).trans
  rw [add_mul _ |A| B]
  refine add_le_add ?_ le_rfl
  rw [mul_right_comm (|χ| * prodCost H C) _ B,← mul_assoc,← mul_assoc]
  gcongr

end Kawasaki.Comparison

