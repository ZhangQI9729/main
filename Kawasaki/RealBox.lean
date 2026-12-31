import Kawasaki.ModePolynomial
import Kawasaki.PairedBesov

/-! Real Fourier coordinates restricted to the whole frequency box
of an odd grid. The multiplier need only be even. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

def EvenSymbol (ψ : Frequency → ℝ) := ∀ k, ψ (-k) = ψ k

def box (N : ℕ) := (freqBox N).preimage address address_inj.injOn

theorem mem_box {i : RealMode} : i ∈ box N ↔ i.1.val ∈ freqBox N := by
  rw [box,Finset.mem_preimage,address]
  split <;> simp

theorem box_sum {E : Type} [AddCommMonoid E] (N : ℕ) (g : Frequency → E) (h : g 0 = 0) :
    ∑ i ∈ box N, g (address i) = ∑ k ∈ freqBox N, g k := by
  apply Finset.sum_preimage
  intro k _ hk
  rwa [show k = 0 from by_contra (fun hn => hk (address_of_nonzero hn))]

theorem box_flip {E : Type} [AddCommMonoid E] (N : ℕ) (g : RealMode → E) :
    ∑ i ∈ box N, g (RealMode.flip i) = ∑ i ∈ box N, g i := by
  apply Finset.sum_bij (fun i _ => RealMode.flip i)
  · exact fun i hi => mem_box.mpr ((mem_box (i := i)).mp hi)
  · exact fun _ _ _ _ e => Function.Involutive.injective flip_flip e
  · exact fun i hi => ⟨RealMode.flip i,mem_box.mpr ((mem_box (i := i)).mp hi),flip_flip i⟩
  · exact fun _ _ => rfl

theorem box_pair (N : ℕ) (f g : RealMode → ℂ) (h : ∀ i, f i + f (RealMode.flip i) =
    g i + g (RealMode.flip i)) : ∑ i ∈ box N, f i = ∑ i ∈ box N, g i := by
  have he := sum_congr (s₁ := box N) rfl fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,box_flip,box_flip,← two_mul,← two_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) he

theorem EvenSymbol.address (h : EvenSymbol ψ) (i : RealMode) :
    ψ (RealMode.address i) = ψ i.1.val := by
  unfold RealMode.address
  split
  · exact h _
  · rfl

def weights (N : ℕ) (u : Frequency → ℝ) (i : box N) := u i.val.1.val

def basis (N : ℕ) (ψ : Frequency → ℝ) (x : Grid N) (i : box N) :=
  ψ i.val.1.val * RealMode.value i.val (gridPoint x)

def spectrum (N : ℕ) (u ψ φ : Frequency → ℝ) (k : Grid N) :=
  ψ (centered k) * φ (centered k) * u (centered k)

theorem basis_pair (i : RealMode) (x y : Torus) :
    (↑(i.value x * i.value y) : ℂ) + ↑((RealMode.flip i).value x * (RealMode.flip i).value y) =
      charT (address i) x * conj (charT (address i) y) +
        charT (address (RealMode.flip i)) x * conj (charT (address (RealMode.flip i)) y) := by
  rcases i with ⟨k,b⟩
  cases b <;> apply Complex.ext <;>
    simp [address,RealMode.flip,value,torusWave,phase,Complex.mul_re,Complex.mul_im] <;>
    ring_nf <;> simp [Real.sq_sqrt] <;> ring

end Chaos
end Kawasaki
