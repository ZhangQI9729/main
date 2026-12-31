import Kawasaki.TimeGrid

/-! A deterministic inequality controlling the uniform norm of every continuous path by the grid values and scaled increments. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]

def initial (hT : 0 < T) (K p : ℕ) (f : C(Window T,E)) :=
  ∑ i ∈ range (K+1), ‖f (atIndex hT K i)‖^p

def change (hT : 0 < T) (K p : ℕ) (j : ℕ) (f : C(Window T,E)) :=
  ∑ i ∈ range (count K (j+1)+1), ((2:ℝ)^j *
    ‖f (atIndex hT (count K (j+1)) i) - f (atIndex hT (count K j) (i/16))‖)^p

theorem initial_nn (hT : 0 < T) (K p : ℕ) (f : C(Window T,E)) :
    0 ≤ initial hT K p f := sum_nonneg fun _ _ => by positivity

theorem change_nn (hT : 0 < T) (K p j : ℕ) (f : C(Window T,E)) :
    0 ≤ change hT K p j f := sum_nonneg fun _ _ => by positivity

variable {hT : 0 < T} {f : C(Window T,E)}

theorem norm_le (hK : 0 < K) (hp : 0 < p) {B : ℝ} (hB : 0 ≤ B)
    (h0 : initial hT K p f ≤ B^p) (h1 : ∀ j, change hT K p j f ≤ B^p) :
    ‖f‖ ≤ 3*B := by
  apply (f.norm_le (by positivity)).mpr
  intro t
  let u j := atIndex hT (count K j) (index (count K j) t)
  have hb (j : ℕ) : ‖f (u j)‖ ≤ (3-2*((2:ℝ)^j)⁻¹)*B := by
    induction j with
    | zero =>
      norm_num only [pow_zero,inv_one,mul_one,show (3:ℝ)-2=1 by norm_num,one_mul]
      have hx : ‖f (atIndex hT K (index K t))‖^p ≤ initial hT K p f :=
        single_le_sum (f := fun i => ‖f (atIndex hT K i)‖^p) (fun _ _ => by positivity)
          (mem_range.mpr (Nat.lt_succ_of_le (index_le hT _ t)))
      simpa only [u,count,pow_zero,mul_one] using le_of_pow_le_pow_left₀ hp.ne' hB (hx.trans h0)
    | succ j hj =>
      let i := index (count K (j+1)) t
      have hx : ((2:ℝ)^j * ‖f (u (j+1)) - f (u j)‖)^p ≤ change hT K p j f := by
        have he := single_le_sum (s := range (count K (j+1)+1)) (f := fun i => ((2:ℝ)^j *
          ‖f (atIndex hT (count K (j+1)) i)-f (atIndex hT (count K j) (i/16))‖)^p)
          (fun _ _ => by positivity) (a := i)
          (mem_range.mpr (Nat.lt_succ_of_le (index_le hT _ t)))
        simpa only [i,index_succ] using he
      have hy := le_of_pow_le_pow_left₀ hp.ne' hB (hx.trans (h1 j))
      rw [mul_comm] at hy
      have hz := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).mpr hy
      refine (norm_le_norm_sub_add _ (f (u j))).trans ((add_le_add hz hj).trans_eq ?_)
      rw [pow_succ,mul_inv_rev,div_eq_mul_inv]
      ring
  apply le_of_tendsto ((f.continuous.tendsto t).comp (approx hT hK t)).norm
  exact Eventually.of_forall fun j => (hb j).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hB)

theorem norm_pow_le (hK : 0 < K) (hp : 0 < p)
    (hs : Summable (fun j => change hT K p j f)) :
    ‖f‖^p ≤ 3^p * (initial hT K p f + ∑' j, change hT K p j f) := by
  let S := initial hT K p f + ∑' j, change hT K p j f
  have hh : 0 ≤ ∑' j, change hT K p j f := tsum_nonneg (fun j => change_nn hT K p j f)
  have hS : 0 ≤ S := add_nonneg (initial_nn _ _ _ _) hh
  have he := Real.rpow_inv_natCast_pow hS hp.ne'
  have hb : ‖f‖ ≤ 3*S^((p:ℝ)⁻¹) := by
    apply norm_le (f := f) (hT := hT) hK hp (by positivity)
    · rw [he]; exact le_add_of_nonneg_right hh
    intro j
    rw [he]
    exact (hs.le_tsum j (fun i _ => change_nn _ _ _ i _)).trans
      (le_add_of_nonneg_left (initial_nn _ _ _ _))
  simpa only [mul_pow,he] using pow_le_pow_left₀ (norm_nonneg _) hb p

end Kawasaki.TimeGrid

