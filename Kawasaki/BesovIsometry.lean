import Kawasaki.FullBesov

/-! The weighted block norm and distributional realization of the full Besov space. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} (H : Cutoff ρ) (s : ℝ)

include H in
theorem full_norm (v : Full ρ s) {C : ℝ} (hc : 0 ≤ C) :
    ‖v‖ ≤ C ↔ BesovBound ρ s (fullModes s v) C := by
  obtain ⟨u,hu⟩ := v.property
  rw [full_recover H s hu]
  constructor
  · intro hv j
    have he : ‖rawBlock j v‖ ≤ C :=
      (ContinuousMap.norm_le _ hc).mpr fun x =>
        ((v : BlockSpace).norm_coe_le_norm (j,x)).trans hv
    rwa [hu,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _)] at he
  intro hv
  apply (BoundedContinuousFunction.norm_le (f := (v : BlockSpace)) hc).mpr
  rintro ⟨j,x⟩
  apply ((rawBlock j v).norm_coe_le_norm x).trans
  rw [hu,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _)]
  exact hv j

include H in
theorem full_range (u : Spectrum) :
    (∃ v : Full ρ s, fullModes s v = u) ↔ ∃ C : ℝ, BesovBound ρ s u C := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨‖v‖,(full_norm H s v (norm_nonneg _)).mp le_rfl⟩
  rintro ⟨C,hC⟩
  let f : C(ℕ,C(Torus,ℂ)) := ⟨fun j => (dyadicWeight s j : ℂ) • block ρ j u,
    continuous_of_discreteTopology⟩
  let b : C(ℕ × Torus,ℂ) := ⟨fun p => f p.1 p.2, by fun_prop⟩
  have hh (x : ℕ × Torus) : ‖b x‖ ≤ C := by
    apply ((f x.1).norm_coe_le_norm x.2).trans
    simp only [f,ContinuousMap.coe_mk,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (weight_pos _ _)]
    exact hC _
  let v := BoundedContinuousFunction.mkOfBound b (C+C)
    (fun i j => (dist_le_norm_add_norm _ _).trans (add_le_add (hh i) (hh j)))
  have he (j) : rawBlock j v = (dyadicWeight s j : ℂ) • block ρ j u := rfl
  exact ⟨⟨v,u,he⟩,full_recover H s he⟩

theorem little_le_full : little H s ≤ full ρ s := by
  intro v hv
  exact ⟨coeff H s ⟨v,hv⟩,fun j => piece_eq H s j ⟨v,hv⟩⟩

def intoFull : Little H s →ₗᵢ[ℂ] Full ρ s where
  toLinearMap := Submodule.inclusion (little_le_full H s)
  norm_map' _ := rfl

theorem intoFull_modes (v : Little H s) : fullModes s (intoFull H s v) = coeff H s v := rfl

theorem intoFull_closed : IsClosed (Set.range (intoFull H s)) :=
  (intoFull H s).isometry.isClosedEmbedding.isClosed_range

end Kawasaki

