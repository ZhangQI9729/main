import Kawasaki.Pairing
import Kawasaki.SampledLattice

/-! §4 e:prep0, as a hypothesis here. This is the moment estimate for the
negative Besov norm of the trigonometric extension, with a finite moment
order. It is independent of all replacement and generator estimates. -/
open Finset Filter Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {N : ℕ}

def extendedMoments (h : Cutoff ρ) (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n)))
    (β : ℕ → ℝ) (m : ℕ → ℤ) (f : ∀ n, Config (Grid (size n)) → Grid (size n) → ℝ) :=
  ∀ s : ℝ, 0 < s → ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    ∑ σ, (K n).gibbs (β n) (m n) σ * ‖extendField h (-s) (f n σ)‖^j ≤ C

def Kac.gridX (K : Kac (Grid N)) (d b : ℝ) :=
  K.rescaled (amplitude d b (mesh N))

def Kac.gridWick (K : Kac (Grid N)) (d b C : ℝ) (j : ℕ)
    (σ : Config (Grid N)) (x : Grid N) := H j (K.gridX d b σ x) C

theorem Kac.gibbs_sum_le (K : Kac (Grid N)) (β : ℝ) (m : ℤ) :
    ∑ σ, K.gibbs β m σ ≤ 1 := by
  unfold gibbs
  rw [← sum_div, ← Kac.part]
  by_cases hp : K.part β m = 0
  · simp [hp]
  rw [div_self hp]

theorem power_one_add {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1+x)^m ≤ 2^m*(1+x^m) := by
  rcases le_total x 1 with h|h
  · apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (pow_nonneg hx m)))
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · refine (pow_le_pow_left₀ (by positivity) (show 1+x ≤ 2*x by linarith) m).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

variable {h : Cutoff ρ} {g d b s : ℝ}

theorem Kac.maximum_ratio (h : Cutoff ρ) (K : Kac (Grid N)) (hg : 0 < g) (hd : 0 < d)
    (hs : 0 < s) (b : ℝ) (σ : Config (Grid N)) :
    K.fieldRatio (rangeParam g b (mesh N)) σ ≤
      (1+d/g*(4^s/(2^s-1))) * mesh N^(-s) * (1+‖extendField h (-s) (K.gridX d b σ)‖) := by
  have he := mesh_pos N
  have he1 := mesh_le_one N
  have hδ : 0 < amplitude d b (mesh N) := by unfold amplitude; positivity
  have hγ := range_positive hg b N
  have h1 : 1 ≤ mesh N^(-s) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos he he1 (by linarith)
  have h2 := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hs)
  let B : ℝ := 4^s/(2^s-1)
  have hB : 0 < B := by unfold B; positivity
  let E := ‖extendField h (-s) (K.gridX d b σ)‖
  have hE : 0 ≤ E := norm_nonneg _
  have hmax : K.maxField σ / rangeParam g b (mesh N) ≤ d/g*B*mesh N^(-s)*E := by
    rw [div_le_iff₀ hγ, maxField]
    apply sup'_le
    intro x _
    have hx := grid_sup h hs (K.gridX d b σ) x
    change |K.field σ x / amplitude d b (mesh N)| ≤ B * mesh N ^ (-s) * E at hx
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ] at hx
    exact hx.trans_eq (by unfold amplitude rangeParam; field_simp)
  change 1 + _ ≤ (1+d/g*B) * mesh N ^ (-s) * (1+E)
  linarith [mul_nonneg (show 0 ≤ d/g*B by positivity) (show 0 ≤ mesh N^(-s) by positivity),
    show 0 ≤ mesh N^(-s)*E by positivity]

variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {m : ℕ → ℤ}

theorem extendedMoments.maximum (hg : 0 < g) (hd : 0 < d)
    (hext : extendedMoments h size K β m (fun n => (K n).gridX d b)) :
    FieldMoments size K β m g b := by
  intro j ζ hz
  obtain ⟨C,hc,hu⟩ := hext ζ hz j
  let A := 1+d/g*(4^ζ/(2^ζ-1))
  have ha : 0 < A := by
    have h2 := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hz)
    unfold A; positivity
  refine ⟨A^j*2^j*(1+C), by positivity, ?_⟩
  filter_upwards [hu] with n hn
  let w := (K n).gibbs (β n) (m n)
  let E (σ) := ‖extendField h (-ζ) ((K n).gridX d b σ)‖
  let Y (σ) := (K n).fieldRatio (rangeParam g b (mesh (size n))) σ
  let t := mesh (size n)^(-ζ)
  have ht : 0 ≤ t := by unfold t; have := mesh_pos (size n); positivity
  have h0 := (K n).gibbs_nonneg (β n) (m n)
  have hsum : ∑ σ, w σ * (1+E σ ^ j) ≤ 1+C := by
    simp only [mul_add, mul_one, sum_add_distrib]
    exact add_le_add ((K n).gibbs_sum_le _ _) hn
  calc
    ∑ σ, w σ * Y σ^j ≤ ∑ σ, ((A*t)^j*2^j) * (w σ * (1+E σ^j)) := by
      refine sum_le_sum fun σ _ => ?_
      rw [mul_left_comm _ (w σ)]
      apply mul_le_mul_of_nonneg_left _ (h0 σ)
      have hY := zero_le_one.trans ((K n).ratio_one (range_positive hg b (size n)) σ)
      refine (pow_le_pow_left₀ hY ((K n).maximum_ratio h hg hd hz b σ) j).trans ?_
      rw [mul_pow _ (1+E σ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (power_one_add (norm_nonneg _) _) (by positivity)
    _ ≤ (A*t)^j*2^j * (1+C) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = A^j*2^j*(1+C)*t^j := by rw [mul_pow]; ring

end Kawasaki
