import Kawasaki.EnergySobolev

/-! Real Fourier truncations as L⁴ functions and exact quadrature of their differences. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

scoped instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Space4 := Lp ℝ 4 haarTorus

def lowReal (ρ : Plane → ℝ) (J : ℕ) (p : Phase) : C(Torus,ℝ) :=
  ⟨_,Complex.continuous_re.comp (low ρ J p).continuous⟩

def profile (ρ : Plane → ℝ) (J : ℕ) (p : Phase) : Space4 :=
  ContinuousMap.toLp 4 haarTorus ℝ (lowReal ρ J p)

theorem lowReal_eq (H : Cutoff ρ) (J : ℕ) (p : Phase) (v : Torus) :
    (lowReal ρ J p v : ℂ) = low ρ J p v :=
  ((spectrum_real 0 p).cut H J).real _ _

theorem low_cont (ρ : Plane → ℝ) (J : ℕ) : Continuous (low ρ J) := by
  apply (trigSum_cont _).comp
  exact continuous_pi fun k => continuous_const.mul ((continuous_apply k).comp (spectrum_cont 0))

theorem profile_cont (ρ : Plane → ℝ) (J : ℕ) : Continuous (profile ρ J) := by
  let F : C(ℂ,ℝ) := ⟨_,Complex.continuous_re⟩
  exact (ContinuousMap.toLp 4 haarTorus ℝ).continuous.comp
    (F.continuous_postcomp.comp (low_cont ρ J))

theorem fourth_norm (f : C(Torus,ℝ)) :
    ‖ContinuousMap.toLp 4 haarTorus ℝ f‖^4 = ∫ v, ‖f v‖^4 ∂haarTorus := by
  have hp : AllLp haarTorus f :=
    fun _ _ => MemLp.of_bound f.continuous.aestronglyMeasurable _ (ae_of_all _ f.norm_coe_le_norm)
  have he := hp.power_norm (by decide : 0 < 4)
  rw [Lp.norm_def,eLpNorm_congr_ae (ContinuousMap.coeFn_toLp haarTorus f),
    toReal_eLpNorm f.continuous.aestronglyMeasurable]
  simpa using he

theorem profile_norm (H : Cutoff ρ) (hJ : 0 < J) (p : Phase) :
    ‖profile ρ J p‖^4 = fourthAt ρ J p := by
  rw [profile,fourth_norm,fourth_eq H hJ]
  simp_rw [← lowReal_eq H,Complex.norm_real]

theorem low_waves (H : Cutoff ρ) (hJ : 0 < J) (hR : 2*J ≤ R) (p : Phase)
    (j : Grid N) :
    lowReal ρ J p (gridPoint j) = waves R N (row ρ J (spectrum 0 p)) j := by
  have hh := nodes_waves H hJ (spectrum_real 0 p) (spectrum_mean 0 p) _ j
  rw [zero_add] at hh
  refine hh.trans (Finset.sum_subset (cut_subset hR) ?_)
  intro i _ hi
  have hl := le_of_not_ge (mt mem_cut.mpr hi)
  push_cast at hl
  simp [row,filterMode,H.zero (by positivity : 0 < (J:ℝ)) hl]

end Kawasaki.Energy

