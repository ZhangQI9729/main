import Kawasaki.BlockPrice

/-! Smooth truncations at any radius on a fixed grid, with their
own variance. The radius may exceed the frequency box. -/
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

def cutVar (K : Kac (Grid N)) (Q : ℝ) (ρ : Plane → ℝ) (J : ℝ) :=
  ∑ k ∈ freqBox N, cutSymbol ρ J k ^ 2 * K.auxVariance Q 1 k

def wick (C : ℝ) (q : ℕ) (f : Grid N → ℝ) (x : Grid N) := H q (f x) C

def noiseError (K : Kac (Grid N)) (Q C : ℝ) (ρ : Plane → ℝ) (q J : ℕ) (f : Grid N → ℝ) :=
  wick C q f - gridCutWick ρ q J (cutVar K Q ρ J) f

theorem cut_pass (H : Cutoff ρ) (hJ : 0 < J) : Pass (cutSymbol ρ J) J :=
  ⟨H.cut_neg J,fun _ => H.nonneg _,H.cut_le_one J,fun _ hk => H.one (by positivity) hk⟩

theorem Critical.cutVar_le (a : Critical K β Q δ m c B D r C) (H : Cutoff ρ)
    (J : ℝ) : |cutVar K Q ρ J| ≤ B*width N := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ a.trace
  apply sum_le_sum
  intro i hi
  have he := a.stable.nonneg hi
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) he)]
  exact mul_le_of_le_one_left he (pow_le_one₀ (H.nonneg _) (H.cut_le_one _ _))

def fieldPrice (H : Cutoff ρ) (B : ℝ) := 1+16*H.smoothC+3*B

theorem fieldPrice_ge (H : Cutoff ρ) (hB : 0 < B) : 1 ≤ fieldPrice H B := by
  unfold fieldPrice; linarith [H.smoothC_pos]

theorem Critical.wick_price (a : Critical K β Q δ m c B D r C) (H : Cutoff ρ)
    (hq : q ≤ 3) (x : Grid N) :
    Expansion (fun y => wick C q y x) q ((fieldPrice H B*width N^2)^q) := by
  have hw := width_one N
  have hh := fieldPrice_ge H a.hB
  have he : Expansion (fun y => y x) 1 1 := by
    simpa only [mass_point,funext (eval_point x)] using Expansion.row (pointRow x)
  apply he.hermite (one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ hw)) _ hq
  rw [abs_of_nonneg a.nonneg,fieldPrice]
  linarith [a.bound,one_le_pow₀ hw (n := 2),mul_le_mul_of_nonneg_left
    (le_self_pow₀ hw (by decide : (2:ℕ) ≠ 0)) a.hB.le,
    mul_nonneg H.smoothC_pos.le (sq_nonneg (width N))]

theorem Critical.cut_price (a : Critical K β Q δ m c B D r C) (H : Cutoff ρ)
    (hq : q ≤ 3) (hJ : 0 < J) (x : Grid N) :
    Expansion (fun y => gridCutWick ρ q J (cutVar K Q ρ J) y x) q
      ((fieldPrice H B*width N^2)^q) := by
  have hw := width_one N
  have he : Expansion (fun y => gridCut ρ J y x) 1 (16*H.smoothC*width N^2) := by
    rw [cutRow_apply]
    exact (Expansion.row _).mono le_rfl (Auxiliary.cut_price H (by exact_mod_cast hJ : (1:ℝ) ≤ J) x)
  apply he.hermite (one_le_mul_of_one_le_of_one_le
    (fieldPrice_ge H a.hB) (one_le_pow₀ hw)) _ hq
  unfold fieldPrice
  linarith [a.cutVar_le H J,sq_nonneg (width N),mul_le_mul_of_nonneg_left
    (le_self_pow₀ hw (by decide : (2:ℕ) ≠ 0)) a.hB.le]

def blockPrice (H : Cutoff ρ) (B : ℝ) (N q : ℕ) :=
  (32*H.smoothC*width N^2)*(2*(fieldPrice H B*width N^2)^q)

theorem Critical.block_price (a : Critical K β Q δ m c B D r C) (H : Cutoff ρ)
    (hz : ‖z₀‖ ≤ 1) (v₀ : Torus) (j : ℕ)
    {F : (Grid N → ℝ) → Grid N → ℝ}
    (he : ∀ x, Expansion (fun y => F y x) q (2*(fieldPrice H B*width N^2)^q)) :
    Expansion (fun y => evaluate (Chaos.row N ρ j z₀ v₀) (F y)) q (blockPrice H B N q) :=
  Expansion.weighted (by have := zero_lt_one.trans_le (fieldPrice_ge H a.hB); positivity)
    he (row_price H hz v₀ j)

end Kawasaki.Auxiliary

