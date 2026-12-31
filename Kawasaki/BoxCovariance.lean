import Kawasaki.RealBox

/-! Covariance of projections sharing the same independent real modes. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

theorem weighted_pair (N : ℕ) (hψ : EvenSymbol ψ) (f : RealMode → ℝ)
    (g : Frequency → ℂ) (h₀ : (ψ 0:ℂ) * g 0 = 0)
    (h : ∀ i : RealMode, (f i:ℂ) + (f (RealMode.flip i):ℂ) =
      g (address i) + g (address (RealMode.flip i))) :
    (↑(∑ i : box N, ψ i.val.1.val * f i.val) : ℂ) =
      ∑ k ∈ freqBox N, (ψ k:ℂ) * g k := by
  rw [← box_sum N (fun k => (ψ k:ℂ) * g k) h₀]
  erw [sum_attach (box N) (fun i => ψ i.1.val * f i),Complex.ofReal_sum]
  apply box_pair
  intro i
  rw [hψ.address,hψ.address,Complex.ofReal_mul,Complex.ofReal_mul]
  change (ψ i.1.val:ℂ) * (f i:ℂ) + (ψ i.1.val:ℂ) * (f (RealMode.flip i):ℂ) =
    (ψ i.1.val:ℂ) * g (address i) + (ψ i.1.val:ℂ) * g (address (RealMode.flip i))
  rw [← mul_add,← mul_add,h]

theorem basis_link (hψ : EvenSymbol ψ) (hφ : EvenSymbol φ) (hu : EvenSymbol u) (hz : u 0 = 0)
    (N : ℕ) : linked (weights N u) (basis N ψ) (basis N φ) (spectrum N u ψ φ) := by
  intro x y
  let q (k : Frequency) := ψ k * φ k * u k
  have hq : EvenSymbol q := fun k => by unfold q; rw [hψ k,hφ k,hu k]
  let G (k : Frequency) := charT k (gridPoint x) * conj (charT k (gridPoint y))
  have hg (i : RealMode) := basis_pair i (gridPoint x) (gridPoint y)
  have he := weighted_pair N hq (fun i => i.value (gridPoint x) * i.value (gridPoint y))
    G (by simp [q,hz]) hg
  refine Eq.trans ?_ (he.trans ?_)
  · apply congrArg Complex.ofReal
    apply sum_congr rfl
    intro i _
    unfold weights basis q
    ring
  · rw [symbol,sum_index]
    exact sum_congr rfl fun k hk => by
      simp only [spectrum,centered_index (mem_freqBox.mp hk),q,G,charT_grid]
      rw [mode_symm (x-y),mode_sub]

theorem basis_variance (hψ : EvenSymbol ψ) (hu : EvenSymbol u) (hz : u 0 = 0)
    (N : ℕ) (x : Grid N) :
    cov (weights N u) (basis N ψ x) (basis N ψ x) =
      ∑ k ∈ freqBox N, ψ k ^ 2 * u k := by
  apply Complex.ofReal_injective
  rw [basis_link hψ hψ hu hz N x x,sub_self,symbol,sum_index,Complex.ofReal_sum]
  apply sum_congr rfl
  intro k hk
  rw [mode_zero_left,mul_one,spectrum,centered_index (mem_freqBox.mp hk),sq]

end Chaos
end Kawasaki
