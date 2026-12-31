import Kawasaki.BlockSums
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Algebra.Module.Basic

/-! §2. Little Hölder–Besov space via the closed span of trigonometric
polynomials in the weighted block norm. We use complex scalars for the
Fourier calculation. Real fields have conjugate-symmetric coefficients. -/
open Finset Real TopologicalSpace
noncomputable section
namespace Kawasaki

abbrev BlockSpace := BoundedContinuousFunction (ℕ × Torus) ℂ

def dyadicWeight (s : ℝ) (j : ℕ) : ℝ := ((2:ℝ)^s)^j

theorem weight_pos (s : ℝ) (j : ℕ) : 0 < dyadicWeight s j := by unfold dyadicWeight; positivity

@[simp] theorem weight_neg (s : ℝ) (j : ℕ) :
    dyadicWeight (-s) j = (dyadicWeight s j)⁻¹ := by
  rw [dyadicWeight, dyadicWeight, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_pow]

variable {ρ : Plane → ℝ}

def pureBlock (ρ : Plane → ℝ) (s : ℝ) (k : Frequency) (j : ℕ) : C(Torus,ℂ) :=
  ((dyadicWeight s j * band ρ j k : ℝ) : ℂ) • charT k

def atom (h : Cutoff ρ) (s : ℝ) (k : Frequency) : BlockSpace := by
  let a := pureBlock ρ s k
  let C := ∑ j ∈ range (modeLevel k+1), ‖a j‖
  have hb (j : ℕ) : ‖a j‖ ≤ C := by
    by_cases hj : j ≤ modeLevel k
    · exact single_le_sum (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hj))
    · have hz : a j = 0 := by
        rw [show a j = pureBlock ρ s k j from rfl, pureBlock, h.band_end (not_le.mp hj),
          mul_zero, Complex.ofReal_zero]
        ext; simp
      rw [hz, norm_zero]
      exact sum_nonneg fun _ _ => norm_nonneg _
  let f : C(ℕ,C(Torus,ℂ)) := ⟨a, continuous_of_discreteTopology⟩
  let b : C(ℕ × Torus,ℂ) := ⟨fun p => f p.1 p.2, by fun_prop⟩
  have hh (x : ℕ × Torus) : ‖b x‖ ≤ C := ((a x.1).norm_coe_le_norm x.2).trans (hb x.1)
  exact BoundedContinuousFunction.mkOfBound b (C+C)
    (fun i j => (dist_le_norm_add_norm _ _).trans (add_le_add (hh i) (hh j)))

@[simp] theorem atom_apply (h : Cutoff ρ) (s : ℝ) (k : Frequency) (j : ℕ) (v : Torus) :
    atom h s k (j,v) = pureBlock ρ s k j v := rfl

def polySpan (h : Cutoff ρ) (s : ℝ) : Submodule ℂ BlockSpace :=
  Submodule.span ℂ (Set.range (atom h s))

def little (h : Cutoff ρ) (s : ℝ) : Submodule ℂ BlockSpace :=
  (polySpan h s).topologicalClosure

abbrev Little (h : Cutoff ρ) (s : ℝ) := ↥(little h s)

instance little_complete (h : Cutoff ρ) (s : ℝ) : CompleteSpace (Little h s) :=
  (polySpan h s).isClosed_topologicalClosure.completeSpace_coe

instance little_separable (h : Cutoff ρ) (s : ℝ) : SeparableSpace (Little h s) :=
  (((Set.countable_range (atom h s)).isSeparable.span (R := ℂ)).closure).separableSpace

instance little_measurable (h : Cutoff ρ) (s : ℝ) : MeasurableSpace (Little h s) := borel _

instance little_borel (h : Cutoff ρ) (s : ℝ) : BorelSpace (Little h s) := ⟨rfl⟩

variable (h : Cutoff ρ) (s : ℝ)

def monomial (k : Frequency) : Little h s :=
  ⟨atom h s k, (polySpan h s).le_topologicalClosure
    (Submodule.subset_span (Set.mem_range_self k))⟩

def encode (S : Finset Frequency) (u : Spectrum) : Little h s :=
  ∑ k ∈ S, (u k) • monomial h s k

def piece (j : ℕ) (v : Little h s) : C(Torus,ℂ) :=
  ⟨fun x => (v : BlockSpace) (j,x), (v : BlockSpace).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem piece_le (j : ℕ) (v : Little h s) : ‖piece h s j v‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
    (v : BlockSpace).norm_coe_le_norm (j,x)

theorem piece_encode (S : Finset Frequency) (u : Spectrum) (j : ℕ) :
    piece h s j (encode h s S u) =
    (dyadicWeight s j : ℂ) • trigSum S (fun k => band ρ j k * u k) := by
  ext v
  simp only [piece, ContinuousMap.coe_mk, encode, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
    monomial, atom_apply, pureBlock, ContinuousMap.smul_apply,
    trigSum_eval, smul_eq_mul, Complex.ofReal_mul, mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem piece_finite {S : Finset Frequency} {u : Spectrum} (hu : covers S u) (j : ℕ) :
    piece h s j (encode h s S u) = (dyadicWeight s j : ℂ) • block ρ j u := by
  rw [piece_encode, h.block_on hu]

theorem finite_block_le {S : Finset Frequency} {u : Spectrum} (hu : covers S u) (j : ℕ) :
    ‖block ρ j u‖ ≤ dyadicWeight (-s) j * ‖encode h s S u‖ := by
  have ht := piece_le h s j (encode h s S u)
  rw [piece_finite h s hu, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (weight_pos _ _)] at ht
  rw [weight_neg, le_inv_mul_iff₀ (weight_pos _ _)]
  exact ht

end Kawasaki
