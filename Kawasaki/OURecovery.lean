import Kawasaki.OUKernel

/-! Variation of constants for continuous solutions of the integrated
scalar OU equation. A Borel inverse is given by limits of finite sums
of increments. No differentiability of the forcing path is needed. -/
open MeasureTheory Filter Set
open Finset hiding Icc Ioc
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
open JumpSystem
namespace OU
variable {f g X M : ℝ → ℝ} {a b c s t T : ℝ}

def convolution (M : ℝ → ℝ) (c t : ℝ) (n : ℕ) :=
  timeSum 0 t n (fun s r => kernel c t s * (M r - M s))

theorem Equation.mesh (h : Equation X M c T) (hx : Continuous X) (ht : t ∈ Icc 0 T) (n : ℕ) :
    convolution M c t n = X t - kernel c t 0 * X 0 +
      c * (timeSum 0 t n (fun s r => kernel c t s * ∫ u in s..r, X u) -
        timeSum 0 t n (fun s r => X r * ∫ u in s..r, kernel c t u)) := by
  have he (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ t) :
      kernel c t s * (M r - M s) =
      (kernel c t r * X r - kernel c t s * X s) +
      c * (kernel c t s * (∫ u in s..r, X u) - X r * ∫ u in s..r, kernel c t u) := by
    rw [h.interval hs hsr (hr.trans ht.2) hx,mul_sub,
      mul_left_comm c (X r),kernel_integral]
    ring
  have hh : timeSum 0 t n (fun s r => kernel c t r * X r - kernel c t s * X s) =
      X t - kernel c t 0 * X 0 := by
    unfold timeSum
    rw [sum_range_sub (fun i => kernel c t (node 0 t n i) * X (node 0 t n i)),
      node_final,node_zero,kernel_end,one_mul]
  rw [← hh]
  simp only [convolution,timeSum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hl,hm,hr⟩ := node_bounds ht.1 hi
  exact he _ _ hl hm hr

theorem Equation.recover (h : Equation X M c T) (hx : Continuous X) (ht : t ∈ Icc 0 T) :
    Tendsto (convolution M c t) atTop (𝓝 (X t - kernel c t 0 * X 0)) := by
  have hl := weighted_limit ht.1 (kernel_cont c t) hx (fun s _ => s)
    (fun _ _ e => ⟨le_rfl,e⟩)
  have hr := weighted_limit ht.1 hx (kernel_cont c t) (fun _ r => r)
    (fun _ _ e => ⟨e,le_rfl⟩)
  simp_rw [mul_comm (X _) (kernel c t _)] at hr
  have he := ((hl.sub hr).const_mul c).const_add (X t - kernel c t 0 * X 0)
  rw [sub_self,mul_zero,add_zero] at he
  exact he.congr fun n => (h.mesh hx ht n).symm

theorem Equation.unique {Y : ℝ → ℝ} (h : Equation X M c T) (g : Equation Y M c T)
    (hx : Continuous X) (hy : Continuous Y) (h0 : X 0 = Y 0) (ht : t ∈ Icc 0 T) :
    X t = Y t := by
  have he := tendsto_nhds_unique (h.recover hx ht) (g.recover hy ht)
  rw [h0] at he
  exact sub_left_inj.mp he

end OU
end Kawasaki
