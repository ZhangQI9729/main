import Kawasaki.EnergyBEL

/-! Integration along a segment in a bounded ball at time one. -/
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
variable {Q : Measure (Noise 1)} {σ : ℝ}
variable {W : Fin 3 → Paths H T} {h : Window T} {J : Noise T → Trajectory T}

variable {β : Noise T → ℝ → Phase} {ξ : Noise T → ℝ} {hr : 0 < r₀}
variable {f : Phase → ℝ} {c : ℝ}

def unitEnd : Window 1 := ⟨1,zero_le_one,le_rfl⟩

theorem bel_segment [IsProbabilityMeasure Q] (H : Cutoff ρ) (hd : Dual ρ C)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) (D M A : ℝ) (hr : 0 < r₀)
    (z : Phase) (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L) (hQ : Wiener 1 σ Q) (hσ : 0 < σ)
    (g : SmoothTest f B) :
    |(∫ w, localizedTest zero_le_one H D M ν A χ r₀ n z unitEnd f p w ∂Q) -
      ∫ w, localizedTest zero_le_one H D M ν A χ r₀ n z unitEnd f q w ∂Q| ≤
        belCost H hr C ν A χ M 1 L σ * B * ‖p-q‖ := by
  let Y (r : Phase) := ∫ w, localizedTest zero_le_one H D M ν A χ r₀ n z unitEnd f r w ∂Q
  let U (u : ℝ) := Y (q + u • (p-q))
  let K := belCost H hr C ν A χ M 1 L σ * B * ‖p-q‖
  have ha : ∀ u ∈ Icc (0:ℝ) 1, ∃ d, HasDerivAt U d u ∧ |d| ≤ K := by
    intro u hu
    have hx : ‖q + u • (p-q)‖ ≤ L := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using
        (convex_closedBall (0:Phase) L).add_smul_sub_mem
          (x := q) (y := p) (by simpa using hq) (by simpa using hp) hu
    obtain ⟨_,_,_,_,he⟩ := localized_bel zero_le_one H hd hn hν hc D M A hr z unitEnd hx
      (p-q) hQ hσ
    obtain ⟨d,hd,_,he'⟩ := he g
    refine ⟨d,?_,by simpa [unitEnd,K] using he'⟩
    have hk := hd.comp_of_eq u ((hasDerivAt_id' u).sub_const u) (sub_self u).symm
    rw [mul_one] at hk
    apply hk.congr_of_eventuallyEq
    exact Eventually.of_forall fun t => congrArg Y (by simp [sub_smul,add_assoc])
  have hb := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := U) (C := K) (fun t ht => (ha t ht).choose_spec.1.differentiableAt)
    (fun t ht => by
      obtain ⟨d,hd,he⟩ := ha t ht
      rwa [hd.deriv,Real.norm_eq_abs]) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [U,Real.norm_eq_abs,Y,K] using hb

end Kawasaki.Energy

