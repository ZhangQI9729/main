import Kawasaki.EnergyItoIBP

/-! An ordered pair of one-sided traces agrees almost surely by predictable integration by parts. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}

variable {ht : 0 ≤ T} {B : Noise T → ℝ → Phase}
    {f : ℕ → Noise T → ℝ → Phase} {V : ℕ → Noise T → ℝ} {Y : ℕ → Noise T → Noise T}
variable {F G : Noise T → ℝ} {D : Set ℝ}


theorem ItoIntegral.traces [IsProbabilityMeasure Q] (g : ItoIntegral ht Q σ R B S)
    (hB : PredictableControl Q R B) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hR : 0 ≤ R)
    (hf : Measurable F) (hb : ∀ w, |F w| ≤ K)
    (hl : ∀ᵐ w ∂Q, ∀ t : ℝ, |t| ≤ 1 → |F (w+t • integratedSignal ht (B w)) - F w| ≤ |t| * L)
    {G₁ G₂ : Noise T → ℝ} (hi : G₁ ≤ᵐ[Q] G₂)
    (hd₁ : ∀ᵐ w ∂Q, HasDerivWithinAt (fun t : ℝ => F (w+t • integratedSignal ht (B w)))
      (G₁ w) (Ioi 0) 0)
    (hd₂ : ∀ᵐ w ∂Q, HasDerivWithinAt (fun t : ℝ => F (w+t • integratedSignal ht (B w)))
      (G₂ w) (Iio 0) 0) :
    G₁ =ᵐ[Q] G₂ ∧ Integrable G₁ Q ∧
      (∀ᵐ w ∂Q, HasDerivAt (fun t : ℝ => F (w+t • integratedSignal ht (B w))) (G₁ w) 0) ∧
      (∫ w, G₁ w ∂Q) = ∫ w, S w * F w ∂Q := by
  obtain ⟨h₁,he₁⟩ := g.ibp hB hQ hσ hR (Or.inl rfl) hf hb hl hd₁
  obtain ⟨h₂,he₂⟩ := g.ibp hB hQ hσ hR (Or.inr rfl) hf hb hl hd₂
  have he : (∫ w, G₂ w - G₁ w ∂Q) = 0 := by rw [integral_sub h₂ h₁,he₂,he₁,sub_self]
  have hh : G₁ =ᵐ[Q] G₂ := by
    have h₀ : 0 ≤ᵐ[Q] fun w => G₂ w - G₁ w := hi.mono fun _ h => sub_nonneg.mpr h
    exact ((integral_eq_zero_iff_of_nonneg_ae h₀ (h₂.sub h₁)).mp he).mono fun _ h =>
      (sub_eq_zero.mp h).symm
  refine ⟨hh,h₁,?_,he₁⟩
  filter_upwards [hd₁,hd₂,hh] with w ha hb he
  rw [← he] at hb
  exact combine_sides hb ha

end Kawasaki.Energy

