import Kawasaki.Counterterm

/-! §5, e:L. Asymptotics with the floor retained. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki
variable {b g ε : ℝ} {size : ℕ → ℕ}

def annulusStep (b ε : ℝ) := (annulus b ε : ℝ)⁻¹

theorem annulusStep_pos (hb : 1/2 ≤ b) (N : ℕ) : 0 < annulusStep b (mesh N) := by
  have := annulus_pos hb (mesh_pos N) (mesh_le_one N)
  unfold annulusStep
  positivity

theorem power_inverse_limit (hn : Tendsto size atTop atTop) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => mesh (size n) ^ (-r)) atTop atTop := by
  have ht : Tendsto (fun n => mesh (size n) ^ r) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(mesh_pow hr).comp hn,
      Eventually.of_forall fun n => Real.rpow_pos_of_pos (mesh_pos _) _⟩
  exact ht.inv_tendsto_nhdsGT_zero.congr'
    (Eventually.of_forall fun n => (Real.rpow_neg (mesh_pos (size n)).le r).symm)

theorem annulus_limit (hn : Tendsto size atTop atTop) (hb : 1/2 ≤ b) :
    Tendsto (fun n => (annulus b (mesh (size n)) : ℝ)) atTop atTop := by
  have ht := power_inverse_limit hn (by linarith : 0 < (3+b)/4)
  rw [neg_div'] at ht
  apply tendsto_atTop.2
  intro R
  filter_upwards [ht.eventually (eventually_ge_atTop (2*R))] with n h
  linarith [annulus_lower hb (mesh_pos (size n)) (mesh_le_one (size n))]

theorem annulusStep_limit (hn : Tendsto size atTop atTop) (hb : 1/2 ≤ b) :
    Tendsto (fun n => annulusStep b (mesh (size n))) atTop (𝓝 0) :=
  (annulus_limit hn hb).inv_tendsto_atTop

theorem mesh_annulus (hε : 0 < ε) (b : ℝ) :
    ε * (annulus b ε : ℝ) ≤ ε ^ ((1-b)/4) := by
  apply (mul_le_mul_of_nonneg_left (Nat.floor_le
    (by positivity : 0 ≤ ε ^ (-(3+b)/4))) hε.le).trans
  rw [show (1-b)/4 = 1+ -(3+b)/4 by ring, Real.rpow_add hε, Real.rpow_one]

theorem annulus_inside (hn : Tendsto size atTop atTop) (hb : 1/2 ≤ b) (hb' : b < 1) :
    Tendsto (fun n => annulusStep b (mesh (size n)) * size n) atTop atTop := by
  apply contains_box (fun _ => annulusStep_pos hb _) (annulusStep_limit hn hb)
  simp only [annulusStep, div_inv_eq_mul]
  exact squeeze_zero (fun _ => mul_nonneg (mesh_pos _).le (Nat.cast_nonneg _))
    (fun _ => mesh_annulus (mesh_pos _) b) ((mesh_pow (by linarith : 0 < (1-b)/4)).comp hn)

theorem range_annulus_lower (hε : 0 < ε) (h1 : ε ≤ 1) (hb : 1/2 ≤ b) (hg : 0 < g) :
    g/2 * ε ^ (-(3*(1-b)/4)) ≤ rangeParam g b ε * annulus b ε := by
  rw [show -(3*(1-b)/4) = b+ -(3+b)/4 by ring, Real.rpow_add hε]
  unfold rangeParam
  linarith [mul_le_mul_of_nonneg_left (annulus_lower hb hε h1)
    (show 0 ≤ g*ε^b by positivity)]

theorem range_annulus_limit (hn : Tendsto size atTop atTop) (hb : 1/2 ≤ b)
    (hb' : b < 1) (hg : 0 < g) :
    Tendsto (fun n => rangeParam g b (mesh (size n)) * annulus b (mesh (size n)))
      atTop atTop := by
  have ht := power_inverse_limit hn (by linarith : 0 < 3*(1-b)/4)
  apply tendsto_atTop_mono _ (ht.const_mul_atTop (by positivity : 0 < g/2))
  exact fun _ => range_annulus_lower (mesh_pos _) (mesh_le_one _) hb hg

theorem annularError_limit (hn : Tendsto size atTop atTop) (hb : 1/2 ≤ b)
    (hb' : b < 1) (hg : 0 < g) :
    Tendsto (fun n => annularError g b (mesh (size n))) atTop (𝓝 0) := by
  simpa only [annularError, Pi.inv_apply, inv_pow, zero_pow (by decide : 2 ≠ 0)] using ((range_annulus_limit hn hb hb' hg).inv_tendsto_atTop.pow 2)

end Kawasaki
