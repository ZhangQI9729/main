import Kawasaki.Interpolation
import Kawasaki.AnnulusBounds

/-! §5. Calculus of counting-measure averages with the argument x+z. -/
open Finset
noncomputable section
namespace Kawasaki
variable {G : Type*} [AddCommGroup G] [Fintype G]
  {p f : G → ℝ} {A : ℝ}

theorem avg_bound (p : G → ℝ) (hf : ∀ x, |f x| ≤ A) (x : G) :
    |avg p f x| ≤ (∑ z, |p z|)*A := by
  rw [avg, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun z _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)

theorem avg_contraction (hp : ∀ z, 0 ≤ p z) (hm : ∑ z, p z = 1)
    (hf : ∀ x, |f x| ≤ A) (x : G) : |avg p f x| ≤ A := by
  simpa only [abs_of_nonneg (hp _), hm, one_mul] using avg_bound p hf x

theorem avg_swap (p q f : G → ℝ) : avg p (avg q f) = avg q (avg p f) := by
  funext x
  simp only [avg, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [add_right_comm x z y, mul_left_comm]

theorem avg_sub (p f g : G → ℝ) : avg p (f-g) = avg p f - avg p g := by
  ext
  simp only [avg, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem avg_add (p f g : G → ℝ) : avg p (f+g) = avg p f + avg p g := by
  ext
  simp only [avg, Pi.add_apply, mul_add, sum_add_distrib]

theorem avg_delta (v : G) (p f : G → ℝ) : avg p (delta v f) = delta v (avg p f) := by
  ext x
  simp only [delta, avg, mul_sub, sum_sub_distrib, add_right_comm x v]

theorem delta_avg (v : G) (p f : G → ℝ) (x : G) :
    delta v (avg p f) x = -avg (delta v p) f (x+v) := by
  have he : ∑ z, p (z+v) * f (x+v+z) = avg p f x := by
    simpa only [Equiv.coe_addRight, ← add_assoc, add_right_comm x v] using
      (Equiv.sum_comp (Equiv.addRight v) (fun z => p z * f (x+z)))
  unfold delta
  conv_rhs =>
    arg 1
    rw [avg]
    simp only [sub_mul, sum_sub_distrib, he]
  simp only [neg_sub, avg]

theorem forward_avg (v : G) (p f : G → ℝ) (m : ℕ) (x : G) :
    forward v (avg p f) m x = (-1:ℝ)^m * avg (forward v p m) f (x+m • v) := by
  induction m generalizing x with
  | zero => simp [forward]
  | succ m ih =>
    simp only [forward, ih, ← mul_sub]
    rw [add_right_comm x v, ← delta, delta_avg, succ_nsmul, ← add_assoc, pow_succ]
    change _ = _ * avg (delta v (forward v p m)) f _
    ring

theorem Kac.apply_avg (K : Kac G) (ht : K.TranslationInvariant) (f : G → ℝ) :
    K.apply f = avg (K.K 0) f := by
  ext x
  have he := K.apply_shift ht x f 0
  rw [zero_add] at he
  rw [he, avg, Kac.apply]
  exact sum_congr rfl fun z _ => by rw [add_comm z x]

end Kawasaki
