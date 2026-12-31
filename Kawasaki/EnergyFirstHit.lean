import Kawasaki.EnergyStoppedPath

/-! First-exit test and the existence of a projected solution up to any prescribed radius. -/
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

theorem no_exit (ht : 0 ≤ T) (h₀ : ‖X ⟨0,le_rfl,ht⟩‖ < R₀)
    (h : ∀ s, (∀ r ≤ s, ‖X r‖ ≤ R₀) → ‖X s‖ < R₀) :
    ∀ s, ‖X s‖ ≤ R₀ := by
  let f := fun t => ‖unfoldPath ht X t‖
  have hf : Continuous f := (unfold_cont ht X).norm
  have h0 : f 0 ≤ R₀ := by
    unfold f
    rw [unfold_at ht X (left_mem_Icc.mpr ht)]
    exact h₀.le
  intro s
  by_contra! hs
  have hs' : R₀ ≤ f s := by unfold f; rw [unfold_eq]; exact hs.le
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc s.property.1 hf.continuousOn
    (show R₀ ∈ Icc (f 0) (f s) from ⟨h0,hs'⟩)
  have hc : IsCompact (Icc (0:ℝ) T ∩ {u | f u = R₀}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨t,⟨ht',et⟩,hl⟩ := hc.exists_isLeast ⟨r,Icc_subset_Icc_right s.property.2 hr,er⟩
  have hb : ‖X ⟨t,ht'⟩‖ = R₀ := (congrArg (‖·‖) (unfold_at ht X ht')).symm.trans et
  apply (h ⟨t,ht'⟩ _).ne hb
  intro u hu
  rcases hu.eq_or_lt with he|hu'
  · exact he.symm ▸ hb.le
  by_contra! hh
  have hi : R₀ ≤ f u := by unfold f; rw [unfold_eq]; exact hh.le
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc u.property.1 hf.continuousOn
    (show R₀ ∈ Icc (f 0) (f u) from ⟨h0,hi⟩)
  exact (not_le.mpr hu') ((hl ⟨Icc_subset_Icc_right u.property.2 hv,ev⟩).trans hv.2)

theorem projected_stopped (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ : ℝ)
    (p : Phase) (Z : Trajectory T) (hR : 0 ≤ R₀) :
    ∃ X : Trajectory T, X ⟨0,le_rfl,ht⟩ = diskPhase n p - diskPath n Z ⟨0,le_rfl,ht⟩ ∧
      ∀ t : Window T, (∀ s ≤ t, ‖X s‖ ≤ R₀) →
        ProjectedShift t.property.1 ρ D M ν A χ n p
          (shorten t.property.2 Z) (shorten t.property.2 X) := by
  let q := diskPhase n p - diskPath n Z ⟨0,le_rfl,ht⟩
  have hq : InBand n q := (diskPhase_band n p).sub (diskPhase_band n _)
  obtain ⟨u,h₀,hu,he⟩ := bounded_ivp ht (bandVector_smooth H hn D M ν A χ)
    (coordinates_cont ht n Z) hR (analyze n q)
  have ha : fromModes u hu ⟨0,le_rfl,ht⟩ = q := by
    change synthesize n (u 0) = q
    rw [h₀,synthesize_analyze,hq.disk_eq]
  exact ⟨fromModes u hu,ha,fun t hr =>
    ⟨fun _ => synthesize_band _,ha,fun _ hi => stopped_change hu ht H hn he t hr hi⟩⟩

end Kawasaki.Energy

