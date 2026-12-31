import Kawasaki.EnergyFinite

/-! Energy relative to any regular reference driven by the same noise. -/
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

def Reference (ht : 0 ≤ T) (H : Cutoff ρ) (M D ν A χ : ℝ) (φ : ℕ → ℕ)
    (w : Noise T) (Z : Trajectory T) :=
  ∃ P Q : ℝ → Rough H, Ready M D χ T φ P Q ∧ (∀ s, unfoldPath ht Z s = loc (P s)) ∧
    ∀ i (s : Window T), obs ν A χ i P Q s = w i s

def EnergySolution (ht : 0 ≤ T) (H : Cutoff ρ) (M D ν A χ : ℝ) (φ : ℕ → ℕ)
    (p : Phase) (w : Noise T) (X : Trajectory T) :=
  Solves ht ρ M D ν A χ φ p w X ∧
    ∃ Z, Reference ht H M D ν A χ φ w Z ∧ FiniteEnergy ht ρ χ (X-Z)

theorem Reference.diff (hx : Reference ht H M D ν A χ φ w X)
    (hy : Reference ht H M D ν A χ φ w Y) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hφ : StrictMono φ) :
    FiniteEnergy ht ρ χ (X-Y) := by
  obtain ⟨x,f,hr,hx,hu⟩ := hx
  obtain ⟨y,g,hr',hy,hv⟩ := hy
  obtain ⟨C,hC⟩ := dual_exists H
  obtain ⟨K,hK⟩ := hr'.cap C A hn
  have ha : Anchor C ν A χ M D T φ y g (max K (‖loc (y 0)‖^2)) :=
    ⟨hC,hn,hc,ht,hφ,hr',hK.mono fun _ hh => hh.trans (le_max_left _ _),le_max_right _ _⟩
  have hd : Driven ν A χ M D T φ y g x f 0 (‖loc (x 0)‖^2) := by
    refine ⟨hr,?_,MemLp.zero,le_rfl,by rw [action_zero]; exact sq_nonneg _⟩
    intro i t hs
    exact (congrArg₂ (· - ·) (hu i ⟨t,hs⟩) (hv i ⟨t,hs⟩)).trans (Adds.zero w i _)
  have he := ha.single hd
  have hs : Spends ht ρ ν χ (X-Y)
      (multiplier H * (oneCost (max K (‖loc (y 0)‖^2)) (‖loc (x 0)‖^2)+1)) := by
    intro J hJ
    obtain ⟨l,hl,hb⟩ := ((hφ.tendsto_atTop.eventually
      (eventually_ge_atTop (2*J))).and (he.paid 1 zero_lt_one)).exists
    apply (outlay_nested ht H hn hc hJ hl _).trans
    apply mul_le_mul_of_nonneg_left _ (multiplier_pos H).le
    apply le_trans (le_of_eq _) hb
    apply integral_congr_ae
    filter_upwards with s
    simp only [unfold_sub,hx,hy,← loc_sub,fee_loc]
  exact hs.finite H hn hc

end Kawasaki.Energy

