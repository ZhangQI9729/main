import Kawasaki.SpectralYoung

/-! One distinguished Fourier input and arbitrary remaining identical factors. Counting norm bounds at the exact exponent. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Chaos
variable {G : Type} [Fintype G] {u v w : G → ℝ} {a b c : ℝ}
variable [AddCommGroup G] {η L : ℝ} {m : ℕ}

def spread (w u : G → ℝ) : ℕ → G → ℝ
  | 0 => u
  | m+1 => freqConv w (spread w u m)

theorem spread_nonneg (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (m : ℕ) :
    ∀ k, 0 ≤ spread w u m k := by
  induction m with
  | zero => exact hu
  | succ m ih => exact freqConv_nonneg hw ih

theorem spread_young (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (ha : 0 < a)
    (hm : (m+1:ℝ)*a < 1) :
    countNorm (1-(m+1:ℝ)*a) (spread w u m) ≤
      countNorm (1-a) w ^ m * countNorm (1-a) u := by
  induction m with
  | zero => simp [spread]
  | succ m ih =>
    push_cast at hm ⊢
    have ha' : (m+1:ℝ)*a < 1 := by linarith
    rw [spread,pow_succ',mul_assoc]
    refine (count_young hw (spread_nonneg hw hu _) (sub_pos.mpr hm)
      (a := 1-a) (b := 1-(m+1:ℝ)*a) ?_ ?_ (by ring)).trans
      (mul_le_mul_of_nonneg_left (ih ha') (countNorm_nonneg hw _))
    · nlinarith [show 0 ≤ (m:ℝ) * a by positivity]
    linarith

theorem spread_eta (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (ha : 0 < η) (ha' : η < 1) (m : ℕ) :
    countNorm (1-η) (spread w u m) ≤
      countNorm (1-η/(m+1:ℝ)) w ^ m * countNorm (1-η/(m+1:ℝ)) u := by
  have h : (m+1:ℝ) * (η/(m+1:ℝ)) = η := mul_div_cancel₀ η (by positivity)
  have he := spread_young hw hu (by positivity : 0 < η/(m+1:ℝ))
    (m := m) (by rwa [h])
  rwa [h] at he

def testWalk (u f : G → ℝ) (x : G) := ∑ k, u k * f (x+k)

theorem test_count (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hv' : ∀ i, v i ≤ 1) (hV : ∑ i, v i ≤ L)
    (ha : 0 < η) (ha' : η < 1) (x : G) :
    testWalk u v x ≤ countNorm (1-η) u * L ^ η := by
  have hc : HolderConjugate (1-η)⁻¹ η⁻¹ := by
    rw [holderConjugate_iff,one_lt_inv₀ (by linarith)]
    constructor
    · linarith
    simp
  have he := inner_le_Lp_mul_Lq_of_nonneg univ hc
    (fun k _ => hu k) (fun k _ => hv (x+k))
  simp only [one_div,inv_inv] at he
  refine he.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow
    (sum_nonneg fun k _ => rpow_nonneg (hv _) _) ?_ ha.le) (countNorm_nonneg hu _))
  have h (i : G) := rpow_le_self_of_le_one (hv i) (hv' i) ((one_lt_inv₀ ha).mpr ha').le
  exact (sum_le_sum fun i _ => h (x+i)).trans
    ((Equiv.sum_comp (Equiv.addLeft x) v).le.trans hV)

end Kawasaki.Chaos

