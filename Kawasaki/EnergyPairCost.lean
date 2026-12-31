import Kawasaki.EnergyGrowthRate

/-! The three projection errors and the finite-mode replacement error. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}

def dissipDiff (ht : 0 ≤ T) (ρ : Plane → ℝ) (ν : ℝ) (m n : ℕ) (X : Trajectory T)
    (s : ℝ) := ν*(gradAt ρ n (unfoldPath ht X s) - gradAt ρ m (unfoldPath ht X s))

theorem dissip_int (ht : 0 ≤ T) (ρ : Plane → ℝ) (ν : ℝ) (m n : ℕ) (X : Trajectory T) :
    Integrable (dissipDiff ht ρ ν m n X) (timeLaw T) :=
  time_int (continuous_const.mul (((gradAt_cont ρ n).comp (unfold_cont ht X)).sub
    ((gradAt_cont ρ m).comp (unfold_cont ht X)))) T

theorem Spends.dissip_limit (hx : Spends ht ρ ν χ X B) (H : Cutoff ρ)
    (hn : 0 < ν) (hc : 0 ≤ χ) (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun j => accum (dissipDiff ht ρ ν (φ j) (ψ j) X) T) atTop (𝓝 0) := by
  have hh := hx.grad_limit H hn hc
  have he := ((hh.comp hψ).sub (hh.comp hφ)).const_mul ν
  rw [sub_self,mul_zero] at he
  refine he.congr fun j => ?_
  unfold accum dissipDiff
  rw [integral_const_mul]
  erw [integral_sub (time_int ((gradAt_cont ρ _).comp (unfold_cont ht X)) T)
    (time_int ((gradAt_cont ρ _).comp (unfold_cont ht X)) T)]
  rfl

def pairError (ht : 0 ≤ T) (C M D ν A χ : ℝ) (φ : ℕ → ℕ) (m n : ℕ)
    (P : ℝ → Rough H) (X Y Z : Trajectory T) (t : ℝ) :=
  pairRate ht C ν A χ D n P (X-Z) (Y-Z) t * massTail (X-Y) m +
    dissipDiff ht ρ ν m n (X-Y) t +
    2*χ*mixedGap ρ m n (unfoldPath ht (X-Z) t) (unfoldPath ht (Y-Z) t) +
    workGap ht ρ D M χ φ m n X Y t

theorem pairError_nn (ht : 0 ≤ T) (C M D A : ℝ) (hn : 0 < ν) (hc : 0 ≤ χ)
    (φ : ℕ → ℕ) (hm : 0 < m) (h : 2*m ≤ n) (P : ℝ → Rough H)
    (X Y Z : Trajectory T) (t : ℝ) :
    0 ≤ pairError ht C M D ν A χ φ m n P X Y Z t :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (rate_pos_pair _ _ _ _ _ hn _ _ _ _ _)
    (norm_nonneg _)) (mul_nonneg hn.le (sub_nonneg.mpr (grad_nested H hm h _))))
    (mul_nonneg (by positivity) (mix_nn _ _ _ _ _))) (workGap_nn _ _ _ _ hc _ _ _ _ _ _)

theorem pairError_int (ht : 0 ≤ T) (C M D ν A χ : ℝ) (φ : ℕ → ℕ) (m n : ℕ)
    (hp : Continuous P) (X Y Z : Trajectory T) :
    Integrable (pairError ht C M D ν A χ φ m n P X Y Z) (timeLaw T) :=
  ((((pairRate_int ht C ν A χ D n hp (X-Z) (Y-Z)).mul_const _).add
    (dissip_int ht ρ ν m n (X-Y))).add
      ((time_int (mixed_cont ht ρ m n (X-Z) (Y-Z)) T).const_mul (2*χ))).add
        (workGap_int _ _ _ _ _ _ _ _ _ _)

end Kawasaki.Energy

