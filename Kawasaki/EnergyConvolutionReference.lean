import Kawasaki.EnergyLinearEnergy

/-! Equivalence of the energy classes defined by a stationary solution and by a linear convolution. -/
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

def LinearReference (ht : 0 ≤ T) (H : Cutoff ρ) (M ν : ℝ) (w : Noise T) (Z : Trajectory T) :=
  ∃ P : ℝ → Rough H, Continuous P ∧ FixedMass P T M ∧ (∀ s, unfoldPath ht Z s = loc (P s)) ∧
    ∀ i (s : Window T), obs ν 0 0 i P 0 s = w i s

theorem Reference.linear_diff (hx : Reference ht H M D ν A χ φ w X)
    (hy : LinearReference ht H M ν w Y) (hn : 0 < ν) (hc : 0 ≤ χ) :
    FiniteEnergy ht ρ χ (X-Y) := by
  obtain ⟨x,f,hx,hX,hx'⟩ := hx
  obtain ⟨y,hy,hm,hY,hy'⟩ := hy
  have he : SameIncrements ν A χ T x y f := fun i s hs =>
    (hx' i ⟨s,hs⟩).trans (hy' i ⟨s,hs⟩).symm
  exact he.finite ht hx (Ready.linear hy hm) hn hc hX hY

theorem Reference.linear_iff (hx : Reference ht H M D ν A χ φ w X)
    (hy : LinearReference ht H M ν w Y) (hn : 0 < ν) (hc : 0 ≤ χ) (Z : Trajectory T) :
    FiniteEnergy ht ρ χ (Z-X) ↔ FiniteEnergy ht ρ χ (Z-Y) := by
  have hf := hx.linear_diff hy hn hc
  constructor
  · intro hz
    have hh := hf.sub hf H hc
    rw [sub_self] at hh
    simpa only [zero_sub,sub_neg_eq_add,sub_add_sub_cancel] using hz.sub (hh.sub hf H hc) H hc
  intro hz
  simpa only [sub_sub_sub_cancel_right] using hz.sub hf H hc

theorem EnergySolution.linear (hx : EnergySolution ht H M D ν A χ φ p w X)
    (hz : LinearReference ht H M ν w Z) (hn : 0 < ν) (hc : 0 ≤ χ) :
    FiniteEnergy ht ρ χ (X-Z) := by
  obtain ⟨_,hy,he⟩ := hx.2
  exact (hy.linear_iff hz hn hc _).mp he

end Kawasaki.Energy

