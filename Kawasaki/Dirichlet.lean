import Kawasaki.GridBernstein

/-! §2, l:extgrid. The sharp rectangular interpolation kernel factors into
one-dimensional Dirichlet kernels. We prove the logarithmic estimates directly. -/
open Finset UnitAddTorus Real
noncomputable section
namespace Kawasaki

def intBand (N : ℕ) := Icc (-(N:ℤ)) (N:ℤ)

@[simp] theorem intBand_zero : intBand 0 = {0} := by simp [intBand]

theorem intBand_succ {A : Type*} [AddCommMonoid A] (a : ℤ → A) (N : ℕ) :
    ∑ k ∈ intBand (N+1), a k =
      a (-(N:ℤ)-1) + (a ((N:ℤ)+1) + ∑ k ∈ intBand N, a k) := by
  have he : intBand (N+1) = insert (-(N:ℤ)-1) (insert ((N:ℤ)+1) (intBand N)) := by
    ext k; simp only [intBand,mem_Icc,mem_insert]; omega
  rw [he,sum_insert (by simp [intBand]; omega),sum_insert (by simp [intBand])]

theorem intBand_diff {A : Type*} [AddCommGroup A] (a : ℤ → A) (N : ℕ) :
    ∑ k ∈ intBand N, (a (k+1) - a k) = a ((N:ℤ)+1) - a (-(N:ℤ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [intBand_succ, ih]
    push_cast
    rw [sub_add_cancel,neg_add, sub_eq_add_neg (-(n:ℤ))]
    abel

def dirichlet (N : ℕ) (v : UnitAddCircle) := ∑ k ∈ intBand N, fourier k v

theorem dirichlet_le (N : ℕ) (v : UnitAddCircle) : mesh N * ‖dirichlet N v‖ ≤ 1 := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mesh_pos N).le).trans
  have he : (intBand N).card = 2*N+1 := by rw [intBand, Int.card_Icc]; omega
  simp only [fourier_apply,Circle.norm_coe,sum_const,he,nsmul_eq_mul,mul_one]
  rw [mesh]
  push_cast
  exact (inv_mul_cancel₀ (by positivity : (2*(N:ℝ)+1) ≠ 0)).le

theorem dirichlet_decay (N : ℕ) (v : UnitAddCircle) :
    ‖v‖ * ‖dirichlet N v‖ ≤ 1/2 := by
  have he : (fourier 1 v - 1) * dirichlet N v =
      fourier ((N:ℤ)+1) v - fourier (-(N:ℤ)) v := by
    unfold dirichlet
    rw [← intBand_diff (fun k => fourier k v),mul_sum]
    exact sum_congr rfl fun k _ => by rw [sub_mul,one_mul,mul_comm,← fourier_add]
  have ht := norm_sub_le (fourier ((N:ℤ)+1) v) (fourier (-(N:ℤ)) v)
  conv_rhs at ht => simp only [fourier_apply,Circle.norm_coe]
  rw [← he,norm_mul] at ht
  linarith [mul_le_mul_of_nonneg_right (circle_phase_lower v) (norm_nonneg (dirichlet N v))]

theorem dirichlet_product (N : ℕ) (v : Torus) :
    evalKernel N (fun _ => 1) v =
      (mesh N * dirichlet N (v 0)) * (mesh N * dirichlet N (v 1)) := by
  have he : trigSum (freqBox N) (fun _ => 1) v =
      dirichlet N (v 0) * dirichlet N (v 1) := by
    rw [trigSum_eval,freqBox,sum_product]
    simp only [dirichlet,intBand,sum_mul_sum,charT,mFourier, ContinuousMap.coe_mk,
      Fin.prod_univ_two,coord, if_true, one_ne_zero, if_false,one_mul]
  rw [evalKernel,show (fun _ : Frequency => ((1:ℝ):ℂ)) = (fun _ => 1) by simp,he]
  ring

def harmonicProfile (m : ℤ) := 2 / (1 + (m.natAbs:ℝ))

theorem dirichlet_shift {N : ℕ} {v : Torus} {x : Grid N} (hx : ‖v-gridPoint x‖ ≤ mesh N/2)
    (z : Grid N) (i : Fin 2) :
    mesh N * ‖dirichlet N ((v-gridPoint (z+x)) i)‖ ≤ harmonicProfile (coord (centered z) i) := by
  let w := (v-gridPoint (z+x)) i
  have hp := (pi_norm_le_iff_of_nonneg (half_pos (mesh_pos N)).le).mp hx i
  have ht := norm_sub_le ((v-gridPoint x) i) w
  have he : (v-gridPoint x) i - w = gridPoint z i := by
    unfold w
    rw [← Pi.sub_apply,sub_sub_sub_cancel_left,gridPoint_add,add_sub_cancel_right]
  rw [he, gridPoint_coord, int_abs_cast] at ht
  rw [harmonicProfile,le_div_iff₀ (by positivity)]
  change mesh N * ‖dirichlet N w‖ * _ ≤ _
  linarith [dirichlet_le N w,dirichlet_decay N w,
    mul_le_mul_of_nonneg_right (ht.trans (add_le_add hp le_rfl)) (norm_nonneg (dirichlet N w))]

end Kawasaki
