import Kawasaki.CurrentAlgebra

/-! The decomposition in p:current on actual spin configurations. The Boolean
index selects the pair estimate (false) or the current estimate (true). -/
open Finset Real
noncomputable section
namespace Kawasaki.Kac
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  (k : Kac G) (β : ℝ) (p : G → ℝ)

def exterior (x y : G) (σ : Config G) :=
  tanh (β * (k.field σ x - k.K x y * spin σ y))

def residual (x : G) (σ : Config G) :=
  k.eta β σ x - k.damp β σ x * k.barEta p β σ x

def leftMult (full : Bool) (x y : G) (σ : Config G) :=
  let D := k.corrected σ x y
  let q := k.K x y
  let A := spin σ y * D
  if full then β*A - β^3*q*k.field σ x*D + β^2*q^2 else A

def rightMult (full : Bool) (x y : G) (σ : Config G) :=
  let D := k.corrected σ x y
  let q := k.K x y
  let A := (k.barEta p β σ x + k.exterior β x y σ - β*q*k.therm β σ y)*D
  if full then β*A - β^3*q*k.field σ y*D - β^2*q^2 else A

def currentErr (full : Bool) (x y : G) (σ : Config G) :=
  let q := k.K x y
  if full then
    2*k.current β σ x y - (1-β*q)*(spin σ x-spin σ y-β*(k.field σ x-k.field σ y)) -
      β^3/3*((k.field σ x+q*spin σ x)^3-(k.field σ y+q*spin σ y)^3)
  else (spin σ x*spin σ y-k.therm β σ x*k.therm β σ y-β*q)*k.corrected σ x y

def currentRem (full : Bool) (x y : G) (σ : Config G) :=
  k.currentErr β full x y σ -
    k.leftMult β full x y σ * k.residual β p x σ -
    k.rightMult β p full x y σ * k.residual β p y σ

omit [DecidableEq G] [AddCommGroup G] in
theorem entry_le_one (x y : G) : k.K x y ≤ 1 :=
  (single_le_sum (f := k.K x) (fun i _ => k.nonneg x i) (mem_univ y)).trans_eq (k.mass x)

omit [DecidableEq G] [AddCommGroup G] in
theorem entry_abs (x y : G) : |k.K x y| ≤ 1 := by
  rw [abs_of_nonneg (k.nonneg x y)]
  exact k.entry_le_one x y

omit [DecidableEq G] [AddCommGroup G] in
theorem therm_small {r : ℝ} (hβ : |β| ≤ 2) {σ : Config G} {x : G} (hh : |k.field σ x| ≤ r) :
    |k.therm β σ x| ≤ 2*r :=
  (tanh_abs _).trans (abs_prod_bound hβ hh)

theorem currentRem_bound (hβ : |β| ≤ 2) (full : Bool) (x y : G) (σ : Config G)
    {r w : ℝ} (hw : w ≤ 1) (hw0 : 0 ≤ w) (hx : |k.field σ x| ≤ r)
    (hy : |k.field σ y| ≤ r) (hq : |k.K x y| ≤ r^2)
    (hD : |k.corrected σ x y| ≤ r^2)
    (hu : |k.barEta p β σ x| ≤ r*w) (hv : |k.barEta p β σ y| ≤ r*w) :
    |k.currentRem β p full x y σ| ≤ 28*r^4*w + 16*r^5*w + 400*r^6 := by
  have hr := (abs_nonneg _).trans hx
  have ha := (spin_abs σ x).le
  have hb := (spin_abs σ y).le
  have hq1 : |k.K x y| ≤ r :=
    le_of_sq_le_sq (by rw [sq]; exact
      (mul_le_of_le_one_right (abs_nonneg _) (k.entry_abs x y)).trans hq) hr
  have ht := k.therm_small β hβ hx
  have hs := k.therm_small β hβ hy
  have hd : |k.damp β σ x - 1| ≤ 2*r := by
    rw [damp, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, spin_abs, one_mul]
    exact ht
  have he (z) : |k.damp β σ z| ≤ 2 := by
    rw [abs_of_pos (k.damp_pos _ _ _)]
    exact (k.damp_bounds _ _ _).2
  have hη : |spin σ y - k.therm β σ y| ≤ 2 :=
    (abs_diff_bound hb (abs_tanh_lt_one _).le).trans (by norm_num)
  have ht₀ : |k.exterior β x y σ| ≤ 4*r :=
    ((tanh_abs _).trans (abs_prod_bound hβ
      (abs_diff_bound hx (abs_prod_bound hq1 hb)))).trans (le_of_eq (by ring))
  have hR := Contact.neighbor_taylor hb hβ hx hq1 hq
  have hpair := Contact.pair_bound hb (spin_sq σ y) hβ hq hs ht₀ hd (he y) hη
    hu hv hw hD hR (spin σ x)
  cases full
  · apply hpair.trans
    linarith only [show 0 ≤ r^4*w by positivity, show 0 ≤ r^5*w by positivity,
      show 0 ≤ r^6 by positivity]
  · have hts' : |k.therm β σ x - k.therm β σ y| ≤ 2 * |k.field σ x - k.field σ y| := by
      apply (tanh_lip _ _).trans
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right hβ (abs_nonneg _)
    exact Contact.current_bound ha hb hβ hq hx hy ht hs (he x) (he y) hu hv hw
      hD rfl (k.current_formula β x y σ) hts' (Contact.thermal_product hβ hx hy) hpair

omit [AddCommGroup G] [DecidableEq G] in
theorem leftMult_bound (hβ : |β| ≤ 2) (full : Bool) (x y : G) (σ : Config G)
    {R : ℝ} (hq : |k.K x y| ≤ R) (hD : |k.corrected σ x y| ≤ R) :
    |k.leftMult β full x y σ| ≤ 20*R := by
  have hR := (abs_nonneg _).trans hq
  have ha := abs_prod_bound (spin_abs σ y).le hD
  have hb := abs_prod_bound (abs_prod_bound (abs_prod_bound (abs_pow_bound hβ 3)
    (k.entry_abs x y)) (k.field_bound σ x)) hD
  have hc := abs_prod_bound (abs_pow_bound hβ 2) (show |k.K x y ^ 2| ≤ R by
    rw [sq]; exact (abs_prod_bound hq (k.entry_abs x y)).trans (by rw [mul_one]))
  cases full
  · exact ha.trans (by linarith)
  · exact (abs_sum_bound (abs_diff_bound (abs_prod_bound hβ ha) hb) hc).trans (by linarith)

omit [DecidableEq G] in
theorem rightMult_bound (hβ : |β| ≤ 2) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    (full : Bool) (x y : G) (σ : Config G) {R : ℝ} (hq : |k.K x y| ≤ R)
    (hD : |k.corrected σ x y| ≤ R) : |k.rightMult β p full x y σ| ≤ 20*R := by
  have hR := (abs_nonneg _).trans hq
  have ht : |k.exterior β x y σ| ≤ 1 := (abs_tanh_lt_one _).le
  have hu : |k.therm β σ y| ≤ 1 := (abs_tanh_lt_one _).le
  have ha := abs_prod_bound (abs_diff_bound (abs_sum_bound (k.barEta_bound p β hp hs σ x) ht)
    (abs_prod_bound (abs_prod_bound hβ (k.entry_abs x y)) hu)) hD
  have hb := abs_prod_bound (abs_prod_bound (abs_prod_bound (abs_pow_bound hβ 3)
    (k.entry_abs x y)) (k.field_bound σ y)) hD
  have hc := abs_prod_bound (abs_pow_bound hβ 2) (show |k.K x y ^ 2| ≤ R by
    rw [sq]; exact (abs_prod_bound hq (k.entry_abs x y)).trans (by rw [mul_one]))
  cases full
  · exact ha.trans (by linarith)
  · exact (abs_diff_bound (abs_diff_bound (abs_prod_bound hβ ha) hb) hc).trans (by linarith)

omit [AddCommGroup G] in
theorem corrected_left {x y z : G} (hx : k.K x z = 0) (hy : k.K y z = 0) (hne : y ≠ z)
    (σ : Config G) : k.corrected (exch x z σ) x y = k.corrected σ x y := by
  by_cases h : y = x
  · subst y; simp [corrected]
  have h1 := k.field_exch x z y σ
  rw [hy, k.symm y x] at h1
  rw [corrected, corrected, (k.distant_fields hx σ).1, spin_exch, spin_exch, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne h hne]
  linarith

omit [AddCommGroup G] in
theorem corrected_right {x y z : G} (hx : k.K x z = 0) (hy : k.K y z = 0) (hne : x ≠ z)
    (σ : Config G) : k.corrected (exch y z σ) x y = k.corrected σ x y := by
  have he (τ : Config G) : k.corrected τ x y = -k.corrected τ y x := by
    unfold corrected; rw [k.symm y x]; ring
  rw [he, he σ, k.corrected_left hy hx hne σ]

omit [AddCommGroup G] in
theorem exterior_exch {x y z : G} (hx : k.K x z = 0) (σ : Config G) :
    k.exterior β x y (exch y z σ) = k.exterior β x y σ := by
  have h := k.field_exch y z x σ
  rw [hx] at h
  unfold exterior
  rw [spin_exch, Equiv.swap_apply_left]
  congr 2
  linarith

omit [AddCommGroup G] in
theorem leftMult_exch {x y z : G} (hx : k.K x z = 0) (hy : k.K y z = 0) (hne : y ≠ z)
    (full : Bool) (σ : Config G) :
    k.leftMult β full x y (exch x z σ) = k.leftMult β full x y σ := by
  by_cases h : y = x
  · subst y; simp [leftMult, corrected, k.diag]
  simp only [leftMult, k.corrected_left hx hy hne, (k.distant_fields hx σ).1,
    spin_exch, Equiv.swap_apply_of_ne_of_ne h hne]

theorem rightMult_exch {x y z : G} (hx : k.K x z = 0) (hy : k.K y z = 0) (hne : x ≠ z)
    (hβ : |β| ≤ 2) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1)
    {P : ℝ} (hu : ∀ z, p z ≤ P) (full : Bool) (σ : Config G) :
    |k.rightMult β p full x y σ - k.rightMult β p full x y (exch y z σ)| ≤
      2 * (2 * (P * ((1 + |β|) * 4)) / lower β) * |k.corrected σ x y| := by
  have ht : k.therm β (exch y z σ) y = k.therm β σ y := by
    rw [therm, therm, (k.distant_fields hy σ).1]
  have hv := k.barEta_variation p β hp hs hu σ x y z
  have hdiff : k.rightMult β p full x y (exch y z σ) - k.rightMult β p full x y σ =
      (if full then β else 1) * (k.barEta p β (exch y z σ) x - k.barEta p β σ x) *
        k.corrected σ x y := by
    simp only [rightMult, k.corrected_right hx hy hne, k.exterior_exch β hx,
      ht, (k.distant_fields hy σ).1]
    split <;> ring
  rw [abs_sub_comm, hdiff]
  exact abs_prod_bound (abs_prod_bound (by split <;> first | exact hβ | norm_num) hv) le_rfl

end Kawasaki.Kac

