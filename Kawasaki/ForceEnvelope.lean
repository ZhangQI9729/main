import Kawasaki.NoiseLaplace
import Kawasaki.ExponentialPeak
import Kawasaki.DriftEstimate

/-! An intentionally coarse polynomial bound suffices for the
variation between observations. Only states in the sector are used. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
    {h : Chain (K.auxStationary β hQ m hm hp) μ X}

def envelope : ℝ := 6+4*rateCost
theorem envelope_pos : 0 < envelope := by
  have := rateCost_pos
  unfold envelope; positivity

theorem force_abs (K : Kac (Grid N)) (hβ : |β| ≤ 2) (ht : |θ| ≤ 2)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hs : |spinMean σ| ≤ 1/2) (x : Grid N) :
    |force K β θ Q δ σ x| ≤ Fintype.card (Grid N)*envelope := by
  have hn : (1:ℝ) ≤ Fintype.card (Grid N) := by exact_mod_cast Fintype.card_pos
  have he := (K.auxError_bound β σ hβ hs x).trans
    (div_le_self (mul_nonneg (by norm_num) rateCost_pos.le) hn)
  have hf : |field K σ x| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (K.field_bound _ _) hs).trans (by norm_num))
  have hu : |θ*field K σ x| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul ht hf (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [force,abs_mul,hQ,show Fintype.card (Grid N)*δ^2/δ =
    Fintype.card (Grid N)*δ by field_simp,abs_of_pos (by positivity : (0:ℝ) <
    Fintype.card (Grid N)*δ)]
  apply mul_le_mul (mul_le_of_le_one_right (by positivity) hd') _ (abs_nonneg _) (by positivity)
  apply (abs_add_le _ _).trans
  apply add_le_add _ he
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add (K.auxTarget_abs β σ x).le hs)) hu).trans
  norm_num

theorem component_abs (K : Kac (Grid N)) (hβ : |β| ≤ 2) (ht : |θ| ≤ 2)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hs : |spinMean σ| ≤ 1/2) (j : Directions N) :
    |component K β θ Q δ j σ| ≤ Fintype.card (Grid N)*envelope := by
  have he := hat_bound (K.apply_bounded (force_abs K hβ ht hd hd' hQ hs)) j.1.val
  unfold component expandGrid
  split
  · exact (Complex.abs_re_le_norm _).trans he
  exact (Complex.abs_im_le_norm _).trans he

theorem basis_abs (j : Directions N) (x : Grid N) : |basis j x| ≤ 1 := by
  apply (wave_abs _ _ _).trans
  split <;> simp

theorem directions_card (N : ℕ) : (Fintype.card (Directions N):ℝ) ≤
    2*Fintype.card (Grid N) := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
  have hn : (freqBox N).card = Fintype.card (Grid N) := by
    simp [card_freqBox,sq]
  push_cast
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    ((card_le_card (erase_subset 0 (freqBox N))).trans hn.le)) (by norm_num)

end Kawasaki.Auxiliary
