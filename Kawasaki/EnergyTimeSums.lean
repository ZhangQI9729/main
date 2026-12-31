import Kawasaki.EnergyTimeLimit

/-! Linearity and uniqueness of the integrated Fourier limits. -/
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
variable {a d : ℝ} {φ₁ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ} {U V R₀ : ℝ → ℝ}

theorem TimeLimit.add (h : TimeLimit T F U) (h' : TimeLimit T G V) :
    TimeLimit T (fun n => F n + G n) (U+V) := by
  refine ⟨fun n => (h.seq n).add (h'.seq n),h.target.add h'.target,?_⟩
  simpa only [← Integrable.toL1_add] using h.conv.add h'.conv

theorem TimeLimit.scale (h : TimeLimit T F U) (c : ℝ) :
    TimeLimit T (fun n t => c * F n t) (fun t => c * U t) := by
  refine ⟨fun n => (h.seq n).const_mul _,h.target.const_mul _,?_⟩
  simpa only [← Integrable.toL1_smul,smul_eq_mul] using h.conv.const_smul c

theorem TimeLimit.congr (h : TimeLimit T F U) (he : ∀ᶠ n in atTop, F n = G n)
    (hg : ∀ n, Integrable (G n) (timeLaw T)) : TimeLimit T G U := by
  refine ⟨hg,h.target,h.conv.congr' ?_⟩
  filter_upwards [he] with n hn
  exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Eventually.of_forall fun t => congrFun hn t)

theorem TimeLimit.unique (h : TimeLimit T F U) (h' : TimeLimit T F V) :
    U =ᵐ[timeLaw T] V := (Integrable.toL1_eq_toL1_iff _ _ _ _).mp
      (tendsto_nhds_unique h.conv h'.conv)

end Kawasaki.Energy

