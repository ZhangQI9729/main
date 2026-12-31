import Kawasaki.EnergyCylinderClosure

/-! L¹ approximation of Borel unit tests by smooth cylinders, for any finite law including a sum of two transition laws. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
variable {k : Frequency} {j m : ℕ} {U : Spectrum}
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}
variable {r₀ : ℝ} {S : Set ℝ}
variable {z : Phase} {v : Noise T} {l : Window T}
variable {b : ℝ → Phase}
variable {Q : Measure (Noise T)} {σ : ℝ}
variable {W : Fin 3 → Paths H T} {h : Window T} {J : Noise T → Trajectory T}

variable {β : Noise T → ℝ → Phase} {ξ : Noise T → ℝ} {hr : 0 < r₀}
variable {f : Phase → ℝ} {c : ℝ}
open scoped ContDiff BoundedContinuousFunction
variable {ε : ℝ} {φ : Modes n → ℝ}

theorem cylinder_L1 {μ : Measure Phase} [IsFiniteMeasure μ]
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (hε : 0 < ε) :
    ∃ (n : ℕ) (g : Modes n → ℝ), ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ x, |g x| ≤ 1) ∧
      (∫ x, ‖f x - g (analyze n x)‖ ∂μ) < ε := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  obtain ⟨v,hv,hvi⟩ := hfi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  have h₀ : (-1:ℝ) ≤ 1 := by norm_num
  let u := fun x => (projIcc (-1) 1 h₀ (v x)).val
  have hu : Continuous u := continuous_subtype_val.comp
    ((LipschitzWith.projIcc h₀).continuous.comp v.continuous)
  have hd (x) : ‖f x - u x‖ ≤ ‖f x - v x‖ := by
    have ha : f x ∈ Icc (-1:ℝ) 1 := abs_le.mp (hb x)
    have hh := (LipschitzWith.projIcc h₀).dist_le_mul (f x) (v x)
    rw [projIcc_of_mem h₀ ha,NNReal.coe_one,one_mul,Subtype.dist_eq,dist_eq_norm,dist_eq_norm] at hh
    exact hh
  have he : (∫ x, ‖f x - u x‖ ∂μ) < ε :=
    lt_of_le_of_lt ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (hfi.sub hvi).norm (ae_of_all _ hd)).trans hv) (half_lt_self hε)
  obtain ⟨g,hg,hk,h₁,ht⟩ := smooth_cylinders hu (fun x => abs_le.mpr (projIcc (-1) 1 h₀ (v x)).property)
  have hh : Tendsto (fun n => ∫ x, ‖f x - g n (analyze n x)‖ ∂μ) atTop
      (𝓝 (∫ x, ‖f x - u x‖ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun n => (hf.sub ((hg n).continuous.comp (analyze_cont n)).measurable).norm.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [norm_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (hb x) (h₁ n _)).trans (by norm_num))
    exact ae_of_all _ fun x => ((ht x).const_sub _).norm
  obtain ⟨n,hn⟩ := (hh.eventually_lt_const he).exists
  exact ⟨n,g n,hg n,hk n,h₁ n,hn⟩

end Kawasaki.Energy

