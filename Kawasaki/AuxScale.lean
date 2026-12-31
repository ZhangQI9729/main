import Kawasaki.SupZ
import Kawasaki.StableMoments
import Kawasaki.SampledRates

/-! Common finite-grid estimates for the stationary auxiliary chain. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {B D r : ℝ}

structure Scale (K : Kac (Grid N)) (β θ Q δ : ℝ) (m : ℤ) (c B : ℝ) : Prop where
  pos : 0 < c
  one : 1 ≤ B
  hd : 0 < δ
  small : B*δ ≤ 1/4
  hq : Q = Fintype.card (Grid N)*δ^2
  large : 1 ≤ Q
  mass : |(m:ℝ)/Fintype.card (Grid N)/δ| ≤ B
  temp : |β| ≤ 2
  linear : |θ| ≤ 2
  invariant : K.TranslationInvariant
  symbols : ∑ k, |K.symbol k| ≤ B*Q
  decay : RateBounds K Q θ c B
  point : ∀ i, InBox N i → 0 ≤ K.auxVariance Q θ i ∧
    K.auxVariance Q θ i ≤ B/(1+freqLen i)^2
  trace : ∑ i ∈ freqBox N, K.auxVariance Q θ i ≤ B*width N

structure Critical (K : Kac (Grid N)) (β Q δ : ℝ) (m : ℤ) (c B D r C : ℝ)
    : Prop extends Scale K β 1 Q δ m c B where
  strength : Q*δ^2 = D
  shift : Q*(β-1) = r + D*C
  renorm : ∑ i ∈ freqBox N, K.auxVariance Q 1 i = C
  lower : 1/2 ≤ β

namespace Scale
variable (h : Scale K β θ Q δ m c B)
include h

theorem hB : 0 < B := zero_lt_one.trans_le h.one
theorem hQ : 0 < Q := zero_lt_one.trans_le h.large
theorem unit : δ ≤ 1 := by linarith [h.small,le_mul_of_one_le_left h.hd.le h.one]

theorem sector : |(m:ℝ)/Fintype.card (Grid N)| ≤ 1/2 := by
  have he := h.mass
  rw [abs_div,abs_of_pos h.hd,div_le_iff₀ h.hd] at he
  linarith [h.small]

theorem spin (he : mag σ = m) : |spinMean σ| ≤ 1/2 := by rw [spinMean,he]; exact h.sector

theorem symbol_small : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4 :=
  small_symbol h.hq h.hd h.symbols h.small

theorem gap (hi : i ∈ freqBox N) (hi' : i ≠ 0) : c ≤ K.auxDecay Q θ i :=
  (le_mul_of_one_le_right h.pos.le (rateWeight_ge_one h.large hi')).trans
    (h.decay i (mem_freqBox.mp hi) hi').1

theorem stable : Stable K Q θ := fun _ hi hi' => h.pos.trans_le (h.gap hi hi')

end Scale

namespace Critical
variable (h : Critical K β Q δ m c B D r C)
include h
theorem hD : 0 < D := h.strength ▸ mul_pos h.hQ (sq_pos_of_pos h.hd)

theorem nonneg : 0 ≤ C := by
  rw [← h.renorm]
  exact sum_nonneg fun i hi => (h.point i (mem_freqBox.mp hi)).1

theorem bound : C ≤ B*width N := h.renorm ▸ h.trace
end Critical
end Kawasaki.Auxiliary
