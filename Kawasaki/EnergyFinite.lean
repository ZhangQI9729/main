import Kawasaki.EnergyPathwise

/-! The untruncated energy class and its characterization by projected integrals. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}

def FiniteEnergy (ht : 0 ≤ T) (ρ : Plane → ℝ) (χ : ℝ) (X : Trajectory T) :=
  (∀ᵐ t ∂timeLaw T, H1 (unfoldPath ht X t)) ∧
  Integrable (fun t => gradFull (unfoldPath ht X t)) (timeLaw T) ∧
  (0 < χ → MemLp (fun t => function4 ρ (unfoldPath ht X t)) 4 (timeLaw T))

theorem Spends.finite (h : Spends ht ρ ν χ X B) (H : Cutoff ρ) (hn : 0 < ν)
    (hc : 0 ≤ χ) : FiniteEnergy ht ρ χ X :=
  ⟨(h.h1 H hn hc).1,(h.h1 H hn hc).2.1,fun hh => (h.l4 H hn hh).1⟩

theorem FiniteEnergy.spends (h : FiniteEnergy ht ρ χ X) (H : Cutoff ρ)
    (hn : 0 < ν) (hc : 0 ≤ χ) : ∃ B, Spends ht ρ ν χ X B := by
  let V := fun t => χ/2*(H.smoothC^4*‖function4 ρ (unfoldPath ht X t)‖^4)
  have hv : Integrable V (timeLaw T) := by
    rcases hc.eq_or_lt with hχ|hχ
    · simp [V,← hχ]
    have he : MemLp (fun t => function4 ρ (unfoldPath ht X t)) (↑(4:ℕ)) (timeLaw T) := by
      simpa using h.2.2 hχ
    exact ((he.integrable_norm_pow (by decide)).const_mul _).const_mul _
  let U := fun t => ν*gradFull (unfoldPath ht X t) + V t
  refine ⟨accum U T,fun J hJ => ?_⟩
  refine integral_mono_ae (time_int ((fee_cont ρ ν χ J).comp (unfold_cont ht X)) T)
    ((h.2.1.const_mul ν).add hv) ?_
  filter_upwards [h.1] with t he
  exact add_le_add (mul_le_mul_of_nonneg_left (he.grad_le H J) hn.le)
    (mul_le_mul_of_nonneg_left (he.fourth_le H hJ) (by positivity))

theorem FiniteEnergy.sub (hx : FiniteEnergy ht ρ χ X) (hy : FiniteEnergy ht ρ χ Y)
    (H : Cutoff ρ) (hc : 0 ≤ χ) : FiniteEnergy ht ρ χ (X-Y) := by
  obtain ⟨_,h⟩ := hx.spends H zero_lt_one hc
  obtain ⟨_,h'⟩ := hy.spends H zero_lt_one hc
  exact (h.sub h' zero_lt_one hc).finite H zero_lt_one hc

end Kawasaki.Energy

