import Kawasaki.LocalNorm

/-! The three maxima in e:thermal under a common envelope. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
open Kac
variable {N : ℕ} {k : Kac (Grid N)} {P : Grid N → ℝ} {β γ u p a L ζ : ℝ}
  {W f : Config (Grid N) → ℝ} {m : ℤ} {j : ℕ}

def fieldTherm (k : Kac (Grid N)) (β : ℝ) (σ : Config (Grid N)) :=
  univ.sup' univ_nonempty (fun x => |k.field σ x| + |k.therm β σ x|)

def bondMax (k : Kac (Grid N)) (σ : Config (Grid N)) :=
  univ.sup' univ_nonempty (fun e : Grid N × Fin 2 => |k.corrected σ e.1 (e.1+axes N e.2)|)

def averageMax (k : Kac (Grid N)) (P : Grid N → ℝ) (β : ℝ) (σ : Config (Grid N)) :=
  univ.sup' univ_nonempty (fun x => |k.barEta P β σ x|)

def thermalNorm (k : Kac (Grid N)) (P : Grid N → ℝ) (β : ℝ) (m : ℤ) (p γ u : ℝ) :=
  gibbsLp k β m p (fieldTherm k β) +
    γ⁻¹ * gibbsLp k β m p (bondMax k) + u⁻¹ * gibbsLp k β m p (averageMax k P β)

theorem sup_bound_all {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) {C : ℝ}
    (h : ∀ i, |f i| ≤ C) : |univ.sup' univ_nonempty f| ≤ C := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty f
  rw [hi]
  exact h i

theorem thermal_norm_le (ht : ∀ i, k.Thermal β P (axes N i) γ u W)
    (hp : 0 < p) (hj : p ≤ j) (hL : 0 < L) (hg : 0 < γ) (hu : 0 < u) {C : ℝ}
    (hm : ∑ σ, k.gibbs β m σ * W σ ^ j ≤ C * L^j) :
    thermalNorm k P β m p γ u ≤ 5*(1+C)^p⁻¹ * γ*L := by
  have ht' := ht 0
  have hf : ∀ σ, |fieldTherm k β σ| ≤ 3*γ*W σ := by
    intro σ
    apply sup_bound_all
    intro x
    rw [abs_of_nonneg (by positivity : 0 ≤ |k.field σ x| + |k.therm β σ x|),therm]
    have hb := tanh_abs (β*k.field σ x)
    rw [abs_mul] at hb
    linarith [ht'.field σ x,mul_le_mul_of_nonneg_right ht'.temp (abs_nonneg (k.field σ x))]
  have hd : ∀ σ, |bondMax k σ| ≤ γ^2*W σ := fun σ =>
    sup_bound_all _ fun e => (abs_abs _).trans_le ((ht e.2).difference σ e.1)
  have hb : ∀ σ, |averageMax k P β σ| ≤ γ*u*W σ := fun σ =>
    sup_bound_all _ fun x => (abs_abs _).trans_le ((ht'.bar σ x).trans_eq (by ring))
  refine (add_le_add (add_le_add (gibbs_norm_le hp hj hL (by positivity) ht'.W_nonneg hf hm)
    (mul_le_mul_of_nonneg_left (gibbs_norm_le hp hj hL (by positivity) ht'.W_nonneg hd hm)
      (by positivity))) (mul_le_mul_of_nonneg_left
        (gibbs_norm_le hp hj hL (by positivity) ht'.W_nonneg hb hm) (by positivity))).trans_eq ?_
  field_simp
  ring

end Kawasaki

