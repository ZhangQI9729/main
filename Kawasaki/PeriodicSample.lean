import Kawasaki.Forward

/-! A compactly supported sample can be differenced on the whole torus:
crossing the boundary of the chosen representatives introduces no new term. -/
noncomputable section
namespace Kawasaki
variable {N : ℕ} {γ R : ℝ} {F : Plane → ℝ}

theorem samplePoint_add (γ : ℝ) (k l : Frequency) :
    samplePoint γ (k+l) = samplePoint γ k + samplePoint γ l := by
  ext <;> simp [samplePoint, mul_add]

theorem point_in_box {z : Frequency} (hγ : 0 < γ)
    (hx : ‖samplePoint γ z‖ ≤ γ * N) : InBox N z := by
  have h (j : ℤ) (hj : |γ*(j:ℝ)| ≤ γ*N) : j.natAbs ≤ N := by
    rw [abs_mul, abs_of_pos hγ, mul_le_mul_iff_right₀ hγ] at hj
    have : |j| ≤ (N:ℤ) := by exact_mod_cast hj
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hx
  exact ⟨h _ hx.1, h _ hx.2⟩

theorem centered_plus (x : Grid N) (d : Frequency) (hγ : 0 < γ)
    (hx : ‖samplePoint γ (centered x) + samplePoint γ d‖ ≤ γ*N) :
    centered (x + index N d) = centered x + d := by
  rw [← samplePoint_add] at hx
  have he := centered_index (point_in_box hγ hx)
  rwa [index_add, centered_cast] at he

theorem periodic_sample (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R) (x : Grid N) (d : Frequency)
    (hγ : 0 < γ) (h : R + ‖samplePoint γ d‖ ≤ γ*N) :
    F (samplePoint γ (centered (x + index N d))) =
      F (samplePoint γ (centered x) + samplePoint γ d) := by
  by_cases hx : F (samplePoint γ (centered x) + samplePoint γ d) = 0
  · by_cases hy : F (samplePoint γ (centered (x + index N d))) = 0
    · exact hy.trans hx.symm
    have hh := centered_plus (x + index N d) (-d) hγ (by
      rw [samplePoint_neg]
      apply (norm_add_le _ _).trans
      rw [norm_neg]
      exact (add_le_add_left (hr _ hy) _).trans h)
    rw [index_neg, add_neg_cancel_right] at hh
    rw [hh, ← samplePoint_add, add_assoc, neg_add_cancel, add_zero]
  rw [centered_plus x d hγ ((hr _ hx).trans
    (le_trans (le_add_of_nonneg_right (norm_nonneg _)) h)), samplePoint_add]

def axisIndex (i : Fin 2) : Frequency := if i = 0 then (1,0) else (0,1)
def unitVector (i : Fin 2) : Plane := if i = 0 then (1,0) else (0,1)

@[simp] theorem index_axis (N : ℕ) (i : Fin 2) :
    index N (axisIndex i) = axes N i := by
  unfold axes axisIndex
  split <;> simp [index]

@[simp] theorem samplePoint_axis (γ : ℝ) (i : Fin 2) :
    samplePoint γ (axisIndex i) = γ • unitVector i := by
  unfold axisIndex unitVector
  split <;> simp [samplePoint]

@[simp] theorem unitVector_norm (i : Fin 2) : ‖unitVector i‖ = 1 := by
  unfold unitVector
  split <;> simp

theorem forward_sample (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R)
    (hγ : 0 < γ) (h1 : γ ≤ 1) (i : Fin 2) (m : ℕ) (h : R + m ≤ γ*N) (x : Grid N) :
    forward (axes N i) (fun y => F (samplePoint γ (centered y))) m x =
      forward (γ • unitVector i) F m (samplePoint γ (centered x)) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have hv : ‖γ • unitVector i‖ ≤ 1 := by
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hγ, unitVector_norm, mul_one]
    have ht := periodic_sample (forward_support hr hv m) x (axisIndex i) hγ (by
      rw [samplePoint_axis]; push_cast at h; linarith)
    rw [index_axis, samplePoint_axis] at ht
    have hb : R + (m:ℝ) ≤ γ * N := by push_cast at h; linarith
    simp only [forward, ih hb, ht]

end Kawasaki
