import Kawasaki.AnnulusSmoothing

/-! §5, l:ann. A finite expansion of the averaged linear residual, with the
last term acting on the spins and all earlier terms on the local field. -/
open Filter Finset Real
open scoped Topology
noncomputable section
namespace Kawasaki
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {k : Kac G}

theorem Kac.avg_apply (ht : k.TranslationInvariant) (p f : G → ℝ) :
    avg (k.apply p) f = avg p (k.apply f) := by
  rw [k.apply_avg ht, k.apply_avg ht]
  funext x
  simp only [avg, sum_mul, mul_sum]
  rw [sum_comm, Finset.sum_comm (f := fun z y => p z * (k.K 0 y * f (x+z+y)))]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.neg G)
    (fun z => ∑ y, p y * (k.K 0 z * f (x+y+z)))]
  refine sum_congr rfl fun z _ => ?_
  rw [← Equiv.sum_comp (Equiv.subRight z)
    (fun y => k.K 0 z * p (y+z) * f (x+y))]
  simp only [Equiv.neg_apply, Equiv.subRight_apply, neg_add_cancel, add_zero, row_even ht,
    sub_eq_add_neg, add_assoc]
  exact sum_congr rfl fun y _ => by ring

theorem Kac.avg_defect (ht : k.TranslationInvariant) (p f : G → ℝ) :
    avg (k.defect p) f = avg p (k.defect f) := by
  rw [defect, defect, avg_sub, ← Kac.avg_apply ht]
  ext x; simp [avg, sub_mul, sum_sub_distrib]

theorem Kac.series (ht : k.TranslationInvariant) (p f : G → ℝ) (m : ℕ) (x : G) :
    avg p (k.defect f) x =
      (∑ j ∈ range m, avg ((k.defect^[j+1]) p) (k.apply f) x) +
      avg ((k.defect^[m+1]) p) f x := by
  induction m with
  | zero => simp [avg_defect ht]
  | succ m ih =>
    rw [ih, sum_range_succ, add_assoc, Function.iterate_succ_apply' k.defect (m+1),
      avg_defect ht, ← Pi.add_apply, ← avg_add, defect, add_sub_cancel]

end Kawasaki
