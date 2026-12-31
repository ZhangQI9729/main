import Kawasaki.LocalCovariance

/-! A dyadic window estimate for a normalized scalar observation.
All constants are independent of the grid and the block index. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}
variable {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {J L n l : ℕ} {q : ℕ} {v₀ : Torus} {z₀ : ℂ}

theorem stage_compatible {U : Frequency → ℝ} (h : Covariance U N B) (H : Cutoff ρ)
    (hi : 2^n ≤ J) (hi' : J ≤ 2^(n+1)) (hl : 2^n ≤ L) (hl' : L ≤ 2^(n+1)) :
    Compatible (weights N U) (Chaos.basis N (stage ρ J)) (Chaos.basis N (stage ρ L))
      (Chaos.spectrum N U (stage ρ J) (stage ρ J))
      (Chaos.spectrum N U (stage ρ L) (stage ρ L))
      (Chaos.spectrum N U (stage ρ J) (stage ρ L))
      (Chaos.massCost B (sizeAt n)) (changeCost B (2^n)) := by
  have g := stage_pass H J
  have f := stage_pass H L
  refine ⟨mass_ge h.pos _,change_nonneg h.pos _,
    basis_link g.even g.even h.even h.zero _,basis_link f.even f.even h.even h.zero _,
    basis_link g.even f.even h.even h.zero _,fun i => (h.bound g g i).1,
    fun i => (h.bound f f i).1,fun i => (h.bound g f i).1,
    stage_mass h H hi' _,stage_mass h H hl' _,stage_mass h H hi' _,
    stage_change h H hi hl,?_⟩
  intro i
  rw [show Chaos.spectrum N U (stage ρ J) (stage ρ L) i =
      Chaos.spectrum N U (stage ρ L) (stage ρ J) i by
        unfold Chaos.spectrum; rw [mul_comm (stage ρ J _)]]
  exact stage_change h H hl hi i

theorem stage_start (K : Kac (Grid N)) (Q : ℝ) (ρ : Plane → ℝ) (hq : 0 < q)
    (z : box N → ℝ) : sample K Q q (stage ρ 1) z = 0 := by
  have hg : ∀ i : Grid N, Chaos.basis N (stage ρ 1) i = 0 := by
    intro i; funext k
    simp [Chaos.basis,stage,k.val.1.nonzero]
  funext i
  simp only [sample,sampledPower,hg,Chaos.lin,Chaos.cov,Pi.zero_apply,zero_mul,sum_const_zero,
    zero_add]
  match q with
  | 0 => omega
  | 1 => rfl
  | q+2 => simp [H]

theorem stage_end (K : Kac (Grid N)) (Q : ℝ) (H : Cutoff ρ) (q : ℕ)
    (hJ : 1 < J) (hN : 2*N ≤ J) :
    sample K Q q (stage ρ J) = sample K Q q 1 := by
  rw [show stage ρ J = cutSymbol ρ J by funext; simp [stage,hJ.not_ge]]
  exact sample_full _ _ _ H (by omega) hN

def factorRow (p j : ℕ) : ℝ := (dyadicWeight 2 j)^(((2*p:ℕ):ℝ)⁻¹)

theorem factorRow_pos (p j : ℕ) : 0 < factorRow p j := rpow_pos_of_pos (Kawasaki.weight_pos _ _) _

theorem factorRow_pow (hp : 0 < p) (j : ℕ) : (factorRow p j)^(2*p) = dyadicWeight 2 j :=
  rpow_inv_natCast_pow (Kawasaki.weight_pos _ _).le (by omega)

def rowStage (K : Kac (Grid N)) (Q : ℝ) (ρ : Plane → ℝ) (p q j : ℕ)
    (u : Grid N → ℝ) (_ : Bool) (J : ℕ) (z : box N → ℝ) :=
  evaluate u (sample K Q q (stage ρ J) z) / factorRow p j

theorem rowStage_pow (K : Kac (Grid N)) (Q : ℝ) (ρ : Plane → ℝ) (hp : 0 < p)
    (q j : ℕ) (u : Grid N → ℝ) (J L : ℕ) (z : box N → ℝ) :
    ‖rowStage K Q ρ p q j u false J z - rowStage K Q ρ p q j u false L z‖^(2*p) =
      evaluate u (sample K Q q (stage ρ J) z - sample K Q q (stage ρ L) z)^(2*p) /
        dyadicWeight 2 j := by
  have he (y y' : Grid N → ℝ) : evaluate u (y-y') = evaluate u y - evaluate u y' := by
    simp [evaluate,mul_sub,sum_sub_distrib]
  rw [rowStage,rowStage,← sub_div,norm_eq_abs,← abs_pow,
    abs_of_nonneg (by rw [pow_mul]; positivity),div_pow,factorRow_pow hp,he]

end Kawasaki.Auxiliary
