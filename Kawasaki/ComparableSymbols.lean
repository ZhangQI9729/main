import Kawasaki.BoxProjection

/-! A logarithmic mass bound and a small sup difference apply to
all even multipliers which agree on the low modes. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

structure Covariance (u : Frequency → ℝ) (N : ℕ) (V : ℝ) : Prop where
  pos : 0 < V
  even : EvenSymbol u
  zero : u 0 = 0
  nonneg : ∀ k ∈ freqBox N, 0 ≤ u k
  decay : ∀ k ∈ freqBox N, u k ≤ V * (freqLen k^2)⁻¹

structure Pass (ψ : Frequency → ℝ) (J : ℕ) : Prop where
  even : EvenSymbol ψ
  nonneg : ∀ k, 0 ≤ ψ k
  le_one : ∀ k, ψ k ≤ 1
  one : ∀ k, freqLen k ≤ J → ψ k = 1

theorem Pass.zero (h : Pass ψ J) : ψ 0 = 1 := h.one _ (by simp)
theorem Pass.mono (h : Pass ψ J) (hl : l ≤ J) : Pass ψ l :=
  {h with one := fun k hk => h.one k (hk.trans (by exact_mod_cast hl))}

def massCost (V : ℝ) (N : ℕ) := 1+V*(8*(1+|log (mesh N)|))
def changeCost (V : ℝ) (J : ℕ) := V*((J:ℝ)^2)⁻¹

theorem mass_ge (hv : 0 < V) (N : ℕ) : 1 ≤ massCost V N :=
  le_add_of_nonneg_right (by positivity)

theorem change_nonneg (hv : 0 < V) (J : ℕ) : 0 ≤ changeCost V J := by
  unfold changeCost; positivity

variable (h : Covariance u N V) (hψ : Pass ψ J) (hφ : Pass φ J)
include h

theorem Covariance.nonnegative (i : box N) : 0 ≤ weights N u i :=
  h.nonneg _ (mem_box.mp i.property)

theorem Covariance.sum :
    ∑ k ∈ freqBox N, u k ≤ massCost V N := by
  apply (sum_le_sum h.decay).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (green_sum N) h.pos.le).trans
    (le_add_of_nonneg_left zero_le_one)

include hψ hφ

theorem Covariance.bound (i : Grid N) :
    0 ≤ spectrum N u ψ φ i ∧ spectrum N u ψ φ i ≤ u (centered i) := by
  have hk := h.nonneg _ (mem_freqBox.mpr (centered_mem i))
  exact ⟨mul_nonneg (mul_nonneg (hψ.nonneg _) (hφ.nonneg _)) hk,
    mul_le_of_le_one_left hk (mul_le_one₀ (hψ.le_one _) (hφ.nonneg _) (hφ.le_one _))⟩

theorem Covariance.total : ∑ i, spectrum N u ψ φ i ≤ massCost V N :=
  (sum_le_sum fun i _ => (h.bound hψ hφ i).2).trans ((sum_centered N u).le.trans h.sum)

theorem Covariance.change (hJ : 0 < J) (i : Grid N) :
    |spectrum N u ψ ψ i - spectrum N u ψ φ i| ≤ changeCost V J := by
  by_cases hi : freqLen (centered i) ≤ J
  · rw [spectrum,spectrum,hψ.one _ hi,hφ.one _ hi,sub_self,abs_zero]
    exact change_nonneg h.pos J
  obtain ⟨ha,ha'⟩ := h.bound hψ hψ i
  obtain ⟨hb,hb'⟩ := h.bound hψ hφ i
  apply (show |spectrum N u ψ ψ i - spectrum N u ψ φ i| ≤ u (centered i)
    from abs_le.mpr ⟨by linarith,by linarith⟩).trans
  apply (h.decay _ (mem_freqBox.mpr (centered_mem i))).trans
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (pow_pos (lt_trans (by positivity) (lt_of_not_ge hi)) 2) (by positivity)).mpr
      (pow_le_pow_left₀ (by positivity) (le_of_not_ge hi) 2)) h.pos.le

theorem Covariance.compatible (hJ : 0 < J) :
    Compatible (weights N u) (basis N ψ) (basis N φ)
      (spectrum N u ψ ψ) (spectrum N u φ φ) (spectrum N u ψ φ)
      (massCost V N) (changeCost V J) := by
  refine ⟨mass_ge h.pos _,change_nonneg h.pos _,
    basis_link hψ.even hψ.even h.even h.zero _,basis_link hφ.even hφ.even h.even h.zero _,
    basis_link hψ.even hφ.even h.even h.zero _,fun i => (h.bound hψ hψ i).1,
    fun i => (h.bound hφ hφ i).1,fun i => (h.bound hψ hφ i).1,
    h.total hψ hψ,h.total hφ hφ,h.total hψ hφ,h.change hψ hφ hJ,?_⟩
  intro i
  rw [show spectrum N u ψ φ i = spectrum N u φ ψ i by unfold spectrum; rw [mul_comm (ψ _)]]
  exact h.change hφ hψ hJ i

end Chaos
end Kawasaki
