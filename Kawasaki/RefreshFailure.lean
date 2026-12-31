import Kawasaki.RefreshTracking
import Kawasaki.RefreshLaw

/-! Accumulation of the comparison failure probability over a finite
number of updates. No independence across times is used. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

variable {m : ℤ} {n : ℕ} {D : ℝ}
open scoped Classical
def failure (p : Prop) : ℝ := if p then 0 else 1

theorem failure_nonneg (p : Prop) : 0 ≤ failure p := by unfold failure; split <;> norm_num

theorem failure_imp {p q r : Prop} (h : p → q → r) :
    failure r ≤ failure p + failure q := by
  unfold failure
  split_ifs <;> norm_num
  tauto

def success (K : Kac (Grid N)) (Q β t l δ V : ℝ) (n : ℕ) (σ : Config (Grid N)) (z : Grid N → ℝ) :=
  Tracks K Q β (cost N δ V) ((1-t*l)^n*(4*Fintype.card (Grid N))) σ z

theorem Scheme.failure_bound (h : Scheme K β t m) (hg : Gap K β t l)
    (hQ : 0 < Q) (hd : 0 < δ) (hv : 1 ≤ V)
    (he : cost N δ V * ∑ i ∈ freqBox N, envelope K Q β i ≤ δ)
    (hm : ∀ σ : Config (Grid N), mag σ = m → atanh |spinMean σ| ≤ δ*V)
    (hp : ∀ n, avg K β t m n (fun _ z => failure (∀ x, |z x| ≤ δ*V)) ≤ D) (n : ℕ) :
    avg K β t m n (fun σ z => failure (success K Q β t l δ V n σ z)) ≤ n*D := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,avg]
    apply sum_nonpos
    intro σ _
    by_cases hσ : mag σ = m
    · have hu : success K Q β t l δ V 0 σ 0 := by
        rw [success,pow_zero,_root_.one_mul]
        exact hg.tracks_init hQ (cost_pos N hd hv).le (h.sector σ hσ)
      simp [failure,hu]
    simp [Kac.gibbs,Kac.weight,hσ]
  | succ n ih =>
    rw [avg]
    let F : Obs N := fun σ z => failure (success K Q β t l δ V n σ z)
    let G : Obs N := fun _ z => failure (∀ x, |z x| ≤ δ*V)
    apply le_trans (b := avg K β t m n (fun σ z => F σ z + G σ z))
    · apply h.mono
      intro σ z hσ _
      apply le_trans _ (one_const K β t σ (F σ z + G σ z)).le
      apply one_mono h.temperature h.step h.small (h.sector σ hσ)
      intro τ ht
      apply failure_imp
      intro hs hz
      rw [success,pow_succ',mul_assoc]
      exact Tracks.step hs hg hQ hd hv he (h.sector σ hσ) (hm σ hσ) hz ht
    rw [avg_add,Nat.cast_succ,add_mul,_root_.one_mul]
    exact add_le_add ih (hp n)

theorem Scheme.terminal (h : Scheme K β t m) (hg : Gap K β t l)
    (hQ : 0 < Q) (hd : 0 < δ) (hv : 1 ≤ V)
    (he : cost N δ V * ∑ i ∈ freqBox N, envelope K Q β i ≤ δ)
    (hm : ∀ σ : Config (Grid N), mag σ = m → atanh |spinMean σ| ≤ δ*V)
    (hp : ∀ n, avg K β t m n (fun _ z => failure (∀ x, |z x| ≤ δ*V)) ≤ D)
    (hb : (1-t*l)^n * (4*Fintype.card (Grid N)) ≤ δ^2)
    {F : Config (Grid N) → ℝ} {G : (Grid N → ℝ) → ℝ}
    (hu : ∀ σ, F σ ≤ A) (ha : 0 ≤ A) (hu' : ∀ z, 0 ≤ G z)
    (hG : avg K β t m n (fun _ z => G z) ≤ L)
    (ht : ∀ σ z, mag σ = m →
      (∀ x, |K.field σ x / δ - z x / δ| ≤ 2 + |spinMean σ / δ|) → F σ ≤ G z) :
    ∑ σ, K.gibbs β m σ * F σ ≤ L + A*(n*D) := by
  rw [← avg_gibbs K β t m n F]
  let B : Obs N := fun σ z => failure (success K Q β t l δ V n σ z)
  apply le_trans (b := avg K β t m n (fun σ z => G z + A*B σ z))
  · apply h.mono
    intro σ z hs _
    by_cases hb' : success K Q β t l δ V n σ z
    · simp only [B,failure,if_pos hb',mul_zero,add_zero]
      exact ht σ z hs (Tracks.conclude hb' hd hb he)
    simp only [B,failure,if_neg hb',mul_one]
    exact (hu σ).trans (le_add_of_nonneg_left (hu' z))
  rw [avg_add,avg_mul]
  exact add_le_add hG (mul_le_mul_of_nonneg_left
    (h.failure_bound hg hQ hd hv he hm hp n) ha)

end Kawasaki.Refresh
