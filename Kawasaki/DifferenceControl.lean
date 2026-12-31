import Kawasaki.TimeControl

/-! Positive regularity of the difference plus the common cutoff
convergence suffices for pathwise equality. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {x y u₁ u₂ v₁ v₂ : ℝ → Rough H} {T M : ℝ} {φ : ℕ → ℕ}

def forcing (χ A : ℝ) (x y v₁ v₂ : ℝ → Rough H) (t : ℝ) :=
  dataSize χ A (x t) (y t) (v₁ t) (v₂ t)

theorem forcing_nonneg (χ A : ℝ) (x y v₁ v₂ : ℝ → Rough H) (t : ℝ) :
    0 ≤ forcing χ A x y v₁ v₂ t := by unfold forcing dataSize; positivity

structure Regular (T D : ℝ) (φ : ℕ → ℕ) (x u v : ℝ → Rough H) : Prop where
  cont : Continuous x
  square : MemLp u 8 (timeLaw T)
  cube : MemLp v 8 (timeLaw T)
  point : ∀ᵐ r ∂timeLaw T, AtPoint H D φ (lower H (x r)) (u r) (v r)

theorem Regular.field (h : Regular T D φ x u₁ v₁) : MemLp x 8 (timeLaw T) :=
  time_cont_lp h.cont.continuousOn _

theorem forcing_lp (h : Regular T D φ x u₁ v₁) (h' : Regular T D φ y u₂ v₂) (χ A : ℝ) :
    MemLp (forcing χ A x y v₁ v₂) 8 (timeLaw T) :=
  ((h.cube.sub h'.cube).norm.const_mul |χ|).add ((h.field.sub h'.field).norm.const_mul |A|)

theorem factor_lp (h : Regular T D φ x u₁ v₁) (h' : Regular T D φ y u₂ v₂) (C χ A R : ℝ) :
    MemLp (fun t => factor H C χ A R (u₁ t) (u₂ t) (y t)) 8 (timeLaw T) := by
  have hi := (h'.field.norm.const_mul H.smoothC).const_mul (prodCost H C*R)
  have hj := ((h.square.norm.add h'.square.norm).add h'.square.norm).add hi
  exact (hj.const_mul (|χ| * prodCost H C)).add (memLp_const |A|)

theorem difference_zero (ht : 0 ≤ T) (hφ : StrictMono φ) (h : Regular T D φ x u₁ v₁)
    (h' : Regular T D φ y u₂ v₂) (hk : 0 ≤ K)
    (hb : ∀ t ∈ Icc 0 T, BesovBound ρ (1/4) (coeff H roughOrder (x t) - coeff H roughOrder (y t))
      (K * eighth (forcing χ A x y v₁ v₂) t)) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  let f := forcing χ A x y v₁ v₂
  have hi := forcing_lp h h' χ A
  obtain ⟨C,hC⟩ := mixed_rule (by norm_num : (0:ℝ) < 1/8) (by norm_num : (1:ℝ)/8 < 1/4)
  have hg := (factor_lp h h' C χ A (K*eighth f T)).mul_const K
  have hz : ∀ t ≤ T, eighth f t = 0 := by
    refine eighth_zero ht hi (forcing_nonneg _ _ _ _ _ _) hg ?_
    filter_upwards [h.point,h'.point,ae_restrict_mem measurableSet_Ioc] with t hx hy hmem
    have hh := point_bound hC hφ hx hy (hb t (Ioc_subset_Icc_self hmem))
      (mul_le_mul_of_nonneg_left (eighth_mono hi hmem.2) hk) χ A
    exact hh.trans_eq (mul_assoc _ _ _).symm
  intro t hmem
  have hh := hb t hmem
  rw [hz t hmem.2,mul_zero,← coeff_sub] at hh
  apply sub_eq_zero.mp
  exact norm_le_zero_iff.mp (little_of_bound H (hh.weaker (by norm_num)))

end Kawasaki.Comparison

