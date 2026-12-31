import Kawasaki.AuxFrequency

/-! Transfer the sampled symbol gap to the linearized auxiliary drift.
A bounded shift is absorbed outside a fixed finite set of frequencies. -/
open Filter Finset Real
open scoped Topology
noncomputable section
namespace Kawasaki

def rateWeight (Q : ℝ) (k : Frequency) := min (freqLen k^2) Q

variable {N : ℕ} {S : Kac (Grid N)} {a b d g c C ν A Q : ℝ}

def RateBounds (T : Kac (Grid N)) (q θ l L : ℝ) : Prop :=
  ∀ k : Frequency, InBox N k → k ≠ 0 →
    l * rateWeight q k ≤ T.auxDecay q θ k ∧ T.auxDecay q θ k ≤ L * rateWeight q k

theorem rateWeight_ge_one (hQ : 1 ≤ Q) {k : Frequency} (hk : k ≠ 0) :
    1 ≤ rateWeight Q k := le_min (one_le_pow₀ (unit_frequency hk)) hQ

theorem scaled_min {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min t 1 * min x y ≤ min (t*x) y ∧ min (t*x) y ≤ max t 1 * min x y := by
  have hm := le_min ht zero_le_one
  constructor
  · apply le_min
    · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hx hy) ht
    · exact (mul_le_of_le_one_left (le_min hx hy) (min_le_right _ _)).trans (min_le_right _ _)
  · rw [mul_min_of_nonneg _ _ (ht.trans (le_max_left _ _))]
    exact min_le_min (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
      (le_mul_of_one_le_left hy (le_max_right _ _))

theorem UniformGap.auxiliary_base (h : UniformGap S (rangeParam g b (mesh N)) c C)
    (hg : 0 < g) (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) :
    RateBounds S (fluctScale d b (mesh N)) 1 (c*min (d^2/g^2) 1) (C*max (d^2/g^2) 1) := by
  intro k hk _
  let q := fluctScale d b (mesh N)
  have hq : 0 < q := fluct_pos hd _ _
  have he : q * gapWeight N (rangeParam g b (mesh N)) k =
      min (d^2/g^2 * freqLen k^2) q := by
    have hqg : q*(mesh N / rangeParam g b (mesh N))^2 = d^2/g^2 :=
      fluct_range (mesh_pos N) g d b
    unfold gapWeight
    rw [mul_min_of_nonneg _ _ hq.le,mul_one,mul_pow,← mul_assoc,hqg]
  have hs := scaled_min (show 0 ≤ d^2/g^2 by positivity) (sq_nonneg (freqLen k)) hq.le
  rw [← he] at hs
  have hx := mul_le_mul_of_nonneg_left (h k hk).1 hq.le
  have hy := mul_le_mul_of_nonneg_left (h k hk).2.1 hq.le
  change _ * min _ q ≤ q*(1-1*S.symbol (index N k)) ∧ q*(1-1*S.symbol (index N k)) ≤ _ * min _ q
  rw [one_mul]
  constructor
  · rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hs.1 hc.le).trans
    rw [mul_left_comm]; exact hx
  · apply hy.trans
    rw [mul_left_comm q,mul_assoc]
    exact mul_le_mul_of_nonneg_left hs.2 hC.le

theorem Kac.shift_bound (T : Kac (Grid N)) (q θ : ℝ) (k : Frequency) :
    |T.auxDecay q θ k - T.auxDecay q 1 k| ≤ |q*(θ-1)| := by
  rw [auxDecay,auxDecay,show q*(1-θ*T.symbol (index N k))-q*(1-1*T.symbol (index N k)) =
    -(q*(θ-1)*T.symbol (index N k)) by ring,abs_neg,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (T.symbol_le _)

theorem RateBounds.shift {θ B L : ℝ} (h : RateBounds S Q 1 c C)
    (hc : 0 < c) (hB : 0 ≤ B) (hL : 0 < L) (hQ : 1 ≤ Q) (hQ' : 2*B/c ≤ Q)
    (hθ : |Q*(θ-1)| ≤ B)
    (hl : ∀ k : Frequency, k ≠ 0 → freqLen k^2 ≤ 2*B/c → L ≤ S.auxDecay Q θ k) :
    RateBounds S Q θ (min (c/2) (L/(1+2*B/c))) (C+B) := by
  intro k hk hi
  have hw := rateWeight_ge_one hQ hi
  have hw' : 0 ≤ rateWeight Q k := zero_le_one.trans hw
  have he := abs_le.mp ((S.shift_bound Q θ k).trans hθ)
  have ha := h k hk hi
  constructor
  · rcases le_total (freqLen k^2) (2*B/c) with hsmall|hbig
    · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hw').trans
      apply le_trans _ (hl k hi hsmall)
      have he' : 0 < 1+2*B/c := by positivity
      rw [div_mul_eq_mul_div,div_le_iff₀ he']
      apply mul_le_mul_of_nonneg_left _ hL.le
      exact (min_le_left _ _).trans (by linarith)
    · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hw').trans
      have hh : 2*B ≤ rateWeight Q k * c := (div_le_iff₀ hc).mp (le_min hbig hQ')
      linarith [ha.1,he.1]
  · linarith [ha.2,he.2,le_mul_of_one_le_right hB hw]

end Kawasaki
