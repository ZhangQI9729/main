import Kawasaki.EnergyBELConvergence
import Mathlib.Geometry.Manifold.SmoothApprox

/-! Compactly supported smooth functions of finitely many coordinates are admissible BEL tests. -/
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

def analyzeMap (n : ℕ) : Phase →L[ℝ] Modes n :=
  ContinuousLinearMap.pi (fun i => readCoord i.val)

theorem cylinder_test (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hb : ∀ x, |φ x| ≤ 1) : SmoothTest (φ ∘ analyze n) 1 := by
  have hh := hd.differentiable (by simp)
  have hm : Differentiable ℝ (analyze n) := (analyzeMap n).differentiable
  refine ⟨hh.comp hm,fun _ => hb _,?_⟩
  obtain ⟨C,hC⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv (by simp))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C,hC₀,fun x y => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hh z) (fun z _ => hC z)
    (mem_univ (analyze n y)) (mem_univ (analyze n x))).trans ?_
  exact mul_le_mul_of_nonneg_left (analyze_norm n (x-y)) hC₀

theorem approx_cylinder (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (n : ℕ) (hr : 0 < r₀) (hε : 0 < ε) :
    ∃ φ : Modes n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, |φ x| ≤ 1) ∧
      ∀ p, ‖p‖ ≤ r₀ → |φ (analyze n p) - f (diskPhase n p)| ≤ 2*ε := by
  let F (x : Modes n) := localizer r₀ ‖x‖ * f (synthesize n x)
  have hc : Continuous F :=
    ((localizer_smooth r₀).continuous.comp continuous_norm).mul (hf.comp (synthesize_cont n))
  have hF (x) : |F x| ≤ 1 := by
    unfold F
    rw [abs_mul,abs_of_nonneg (localizer_mem _ _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (localizer_mem _ _).2).trans (hb _)
  have hs : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Modes n) (2*r₀)) fun x hx => ?_
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    unfold F
    rw [localizer_zero hr hx.le,zero_mul]
  obtain ⟨g,hg,he,hg'⟩ := hc.exists_contDiff_approx ⊤ (ε := fun _ => ε)
    continuous_const (fun _ => hε)
  have he' (x) : |g x - F x| < ε := by simpa [Real.dist_eq] using he x
  have hu (x) : |g x / (1+ε)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 1+ε),div_le_iff₀ (by positivity),one_mul]
    linarith [abs_sub_abs_le_abs_sub (g x) (F x),hF x,he' x]
  refine ⟨fun x => g x / (1+ε),hg.div_const _,(hs.mono hg').mono ?_,hu,?_⟩
  · exact fun x h hx => h (by simp [hx])
  intro p hp
  let x := analyze n p
  have h₀ : F x = f (diskPhase n p) := by
    dsimp [F,x]
    rw [localizer_one hr ((analyze_norm n p).trans hp),one_mul,synthesize_analyze]
  have h₁ : |g x/(1+ε) - g x| ≤ ε := by
    rw [show g x/(1+ε) - g x = -(g x/(1+ε)*ε) by field_simp; ring,abs_neg,abs_mul,abs_of_pos hε]
    exact mul_le_of_le_one_left hε.le (hu x)
  rw [← h₀]
  exact (abs_sub_le _ (g x) _).trans (by linarith [he' x])

end Kawasaki.Energy

