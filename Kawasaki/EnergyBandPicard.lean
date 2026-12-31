import Kawasaki.EnergyBandClip

/-! Global Picard solution of the stopped equation on the prescribed time interval. -/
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
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}
open scoped NNReal
open Metric
variable {R₀ : ℝ} {F : Modes n × Modes n → Modes n} {v₀ : ℝ → Modes n}

theorem bounded_ivp (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) (hv : Continuous v₀)
    (hR : 0 ≤ R₀) (x : Modes n) :
    ∃ u : ℝ → Modes n, u 0 = x ∧ ContinuousOn u (Icc 0 T) ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt u (boundedSpeed R₀ F v₀ s (u s)) (Icc 0 T) s := by
  obtain ⟨L,K,hL,hK⟩ := bounded_field hF hv hR T
  let a : ℝ≥0 := ⟨L*T,mul_nonneg L.coe_nonneg ht⟩
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,ht⟩
  have hf : IsPicardLindelof (boundedSpeed R₀ F v₀) t₀ x a 0 L K := by
    refine ⟨fun s hs => (hK s hs).lipschitzOnWith,fun y _ =>
      (hF.continuous.comp (continuous_const.prodMk hv)).continuousOn,
        fun s hs y _ => hL s hs y,?_⟩
    simp [t₀,a,ht]
  obtain ⟨u,h₀,hu⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (show x ∈ closedBall x (↑(0 : ℝ≥0) : ℝ) by simp)
  exact ⟨u,h₀,fun s hs => (hu s hs).continuousWithinAt,hu⟩

theorem Changes.of_derivative {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hg : Continuous g) (h : ∀ s ∈ Ioo 0 T, HasDerivAt f (g s) s) :
    Changes T f g := by
  refine ⟨time_int hg T,fun s hs => ?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hf.mono (Icc_subset_Icc_right hs.2))
    (fun u hu => h u (Ioo_subset_Ioo_right hs.2 hu)) (hg.intervalIntegrable 0 s)
  rw [intervalIntegral.integral_of_le hs.1] at he
  unfold timeLaw
  rw [he]
  ring

end Kawasaki.Energy

