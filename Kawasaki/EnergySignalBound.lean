import Kawasaki.EnergySignalDisk

/-! At fixed resolution, one bound on all perturbations suffices for differentiation under the integral. -/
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


def signalHeat (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (b : ℝ → Phase) :=
  heatSolve ht ν n (bandSignal n (integratedSignal ht b))

private theorem hom_bound {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G}
    (hF : Continuous F) (he : ∀ u : ℝ, ∀ X, F (u • X) = u • F X)
    (ht : 0 ≤ T) (hK : 0 ≤ K) :
    ∃ L : ℝ, ∀ X, ‖X‖ ≤ T*K → ‖F X‖ ≤ L := by
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (hF.norm.continuousAt (x := 0)) 1 zero_lt_one
  let u := δ / (T*K+1)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨(1 + ‖F 0‖)/u,fun X hg => ?_⟩
  have hx : dist (u • X) 0 < δ := by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hu]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hg hu.le)
      (lt_of_lt_of_eq (mul_lt_mul_of_pos_left (lt_add_one _) hu) ?_)
    exact div_mul_cancel₀ _ (by positivity : T*K+1 ≠ 0)
  specialize h hx
  rw [Real.dist_eq,he,norm_smul,Real.norm_eq_abs,abs_of_pos hu,mul_comm] at h
  exact (le_div_iff₀ hu).mpr (sub_lt_iff_lt_add.mp (lt_of_le_of_lt (le_abs_self _) h)).le

theorem signalHeat_bound (ht : 0 ≤ T) (H : Cutoff ρ) (hK : 0 ≤ K) (ν : ℝ) (n : ℕ) :
    ∃ L : ℝ, ∀ b : ℝ → Phase, MemLp b 2 (timeLaw T) → (∀ t, ‖b t‖ ≤ K) →
      ‖projectedModes H (1/2) n (signalHeat ht ν n b)‖ ≤ L := by
  let F := projectedModes H (1/2) n ∘ heatSolve ht ν n
  have hF : Continuous F := (projectedModes_continuous H _ n).comp (heatSolve ht ν n).continuous
  obtain ⟨L,hL⟩ := hom_bound (F := F) hF (fun u X => by
    simp only [F,Function.comp_apply,map_smul,projectedModes_smul]) ht hK
  exact ⟨L,fun b hb g => hL _ (integratedSignal_bound ht hb hK g n)⟩

end Kawasaki.Energy

