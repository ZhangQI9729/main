import Kawasaki.RefreshUpdate

/-! Uniformization on a fixed magnetization sector. A finite number
of steps suffices, so expectations are defined by finite sums. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

variable {m : ℤ} {n : ℕ}
def one (K : Kac (Grid N)) (β t : ℝ) (σ : Config (Grid N)) (F : Config (Grid N) → ℝ) :=
  F σ + K.auxGenerator β t F σ

theorem one_add (K : Kac (Grid N)) (β t : ℝ) (σ : Config (Grid N))
    (F G : Config (Grid N) → ℝ) :
    one K β t σ (fun τ => F τ + G τ) = one K β t σ F + one K β t σ G := by
  have he (a b c d : ℝ) : a + b - (c + d) = (a-c)+(b-d) := by ring
  simp only [one,Kac.auxGenerator,he,mul_add,sum_add_distrib]
  ring

theorem one_mul (K : Kac (Grid N)) (β t : ℝ) (σ : Config (Grid N))
    (r : ℝ) (F : Config (Grid N) → ℝ) :
    one K β t σ (fun τ => r*F τ) = r*one K β t σ F := by
  simp only [one,Kac.auxGenerator,← mul_sub,mul_left_comm (K.auxRate β σ _ _) r,
    ← mul_sum,mul_add,mul_left_comm t r]

theorem one_const (K : Kac (Grid N)) (β t : ℝ) (σ : Config (Grid N)) (r : ℝ) :
    one K β t σ (fun _ => r) = r := by simp [one,Kac.auxGenerator]

theorem exit_le (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) :
    (∑ x, ∑ y, K.auxRate β σ x y) ≤ Fintype.card (Grid N)/auxFloor := by
  apply (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    K.auxRate_bound β σ x y hβ hσ).trans
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  have := auxFloor_pos
  exact le_of_eq (by field_simp)

theorem one_mono (hβ : |β| ≤ 2) (ht : 0 < t) (ht' : t*Fintype.card (Grid N) ≤ auxFloor)
    (hσ : |spinMean σ| ≤ 1/2) {F G : Config (Grid N) → ℝ}
    (h : ∀ τ, mag τ = mag σ → F τ ≤ G τ) :
    one K β t σ F ≤ one K β t σ G := by
  let q := ∑ x, ∑ y, K.auxRate β σ x y
  have hu : t * q ≤ 1 :=
    (mul_le_mul_of_nonneg_left (exit_le hβ hσ) ht.le).trans (by
      rw [← mul_div_assoc,div_le_one auxFloor_pos]; exact ht')
  have he (U : Config (Grid N) → ℝ) : one K β t σ U =
      (1-t*q)*U σ+t*∑ x, ∑ y, K.auxRate β σ x y * U (exch x y σ) := by
    simp only [one,Kac.auxGenerator,mul_sub,sum_sub_distrib,← sum_mul,q]
    ring
  rw [he,he]
  refine add_le_add (mul_le_mul_of_nonneg_left (h _ rfl) (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (h _ (mag_exch _ _ _)) (K.auxRate_nonneg _ _ _ _)) ht.le)

abbrev Obs (N : ℕ) := Config (Grid N) → (Grid N → ℝ) → ℝ

def avg (K : Kac (Grid N)) (β t : ℝ) (m : ℤ) : ℕ → Obs N → ℝ
  | 0, F => ∑ σ, K.gibbs β m σ * F σ 0
  | n+1, F => avg K β t m n (fun σ z => one K β t σ (fun τ => F τ (nextZ K β t σ τ z)))

theorem avg_add (K : Kac (Grid N)) (β t : ℝ) (m : ℤ) (n : ℕ) (F G : Obs N) :
    avg K β t m n (fun σ z => F σ z + G σ z) = avg K β t m n F + avg K β t m n G := by
  induction n generalizing F G with
  | zero => simp only [avg,mul_add,sum_add_distrib]
  | succ n ih => simp only [avg,one_add,ih]

theorem avg_mul (K : Kac (Grid N)) (β t : ℝ) (m : ℤ) (n : ℕ) (r : ℝ) (F : Obs N) :
    avg K β t m n (fun σ z => r * F σ z) = r*avg K β t m n F := by
  induction n generalizing F with
  | zero => simp only [avg,mul_sum,mul_left_comm r (K.gibbs _ _ _)]
  | succ n ih => simp only [avg,one_mul,ih]

theorem avg_sum (K : Kac (Grid N)) (β t : ℝ) (m : ℤ) (n : ℕ)
    {ι : Type} (s : Finset ι) (F : ι → Obs N) :
    avg K β t m n (fun σ z => ∑ i ∈ s, F i σ z) = ∑ i ∈ s, avg K β t m n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using avg_mul K β t m n 0 (fun _ _ => 0)
  | @insert i s hi ih => simp only [sum_insert hi,avg_add,ih]

theorem avg_gibbs (K : Kac (Grid N)) (β t : ℝ) (m : ℤ) (n : ℕ)
    (F : Config (Grid N) → ℝ) :
    avg K β t m n (fun σ _ => F σ) = ∑ σ, K.gibbs β m σ * F σ := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => rw [avg,ih]; simp only [one,mul_add,sum_add_distrib,K.aux_invariant,add_zero]

structure Scheme (K : Kac (Grid N)) (β t : ℝ) (m : ℤ) : Prop where
  mass : ∑ σ, K.gibbs β m σ = 1
  temperature : |β| ≤ 2
  step : 0 < t
  small : t*Fintype.card (Grid N) ≤ auxFloor
  sector : ∀ σ : Config (Grid N), mag σ = m → |spinMean σ| ≤ 1/2

namespace Scheme
variable (h : Scheme K β t m)
include h
theorem const (n : ℕ) (r : ℝ) : avg K β t m n (fun _ _ => r) = r := by
  rw [avg_gibbs,← sum_mul,h.mass,_root_.one_mul]

theorem mono {F G : Obs N} (hp : ∀ σ z, mag σ = m → (∑ x, z x) = 0 → F σ z ≤ G σ z) :
    avg K β t m n F ≤ avg K β t m n G := by
  induction n generalizing F G with
  | zero =>
    apply sum_le_sum
    intro σ _
    by_cases hm : mag σ = m
    · exact mul_le_mul_of_nonneg_left (hp _ _ hm (by simp)) (K.gibbs_nonneg _ _ _)
    simp [Kac.gibbs,Kac.weight,hm]
  | succ n ih =>
    rw [avg,avg]
    apply ih
    intro σ z hm hz
    have hs := h.sector σ hm
    apply one_mono h.temperature h.step h.small hs
    intro τ hτ
    exact hp _ _ (hτ.trans hm) (nextZ_center K β t (by linarith : |spinMean σ| < 1) hτ hz)

end Scheme
end Kawasaki.Refresh
