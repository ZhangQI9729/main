import Kawasaki.EnergyBandResidual

/-! Existence, uniqueness and differentiability of the Galerkin map on the entire path space. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

theorem residual_surj (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) :
    Function.Surjective (residual ht (drift_smooth H hn D M ν A χ)) := by
  intro V
  obtain ⟨Z,hz⟩ := linear_response ht ν n V
  obtain ⟨X,hx,_⟩ := projected_exists ht H hn hν hc D M A (Z ⟨0,le_rfl,ht⟩) Z
  exact ⟨X+Z,(hx.residual_eq H hn).trans hz⟩

theorem response_solves (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (V : Trajectory T) :
    residual ht (drift_smooth H hn D M ν A χ)
      (response ht (drift_smooth H hn D M ν A χ) V) = V :=
  Function.rightInverse_invFun (residual_surj ht H hn hν hc D M A) V

theorem response_smooth (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) :
    Differentiable ℝ (response ht (drift_smooth H hn D M ν A χ)) := by
  intro V
  obtain ⟨X,rfl⟩ := residual_surj ht H hn hν hc D M A V
  exact (response_derivative ht _ X).hasFDerivAt.differentiableAt

theorem residual_band (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n)
    (he : residual ht (drift_smooth H hn D M ν A χ) X = V)
    (hv : ∀ t, InBand n (V t)) : ∀ t, InBand n (X t) := by
  have hi := sub_eq_iff_eq_add.mp he
  intro t
  rw [hi]
  exact (hv t).add (primitive_band ht (X := bandForce H hn D M ν A χ X)
    (fun u => drift_band _ _ _ _ _ _ _ (X u)) t)

end Kawasaki.Energy

