import Kawasaki.DualLift

/-! Smooth Wick powers of a distribution-valued process and their L⁸ convergence in probability. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

def dualCut (H : Cutoff ρ) (D : ℝ → W → ClassicalDual) (c : ℝ) (q J : ℕ) (y : W × ℝ) :=
  encode H (-(1/8)) (freqBox (2*q*J))
    (wickApprox ρ c q J (classical.symm (D (max 0 y.2) y.1)).modes)

def DualWick (H : Cutoff ρ) (P : Measure W) (D : ℝ → W → ClassicalDual)
    (c : ℝ) (q : ℕ) (G : W × ℝ → Rough H) : Prop :=
  Measurable G ∧ ∀ T : ℝ, 0 ≤ T →
    (∀ᵐ w ∂P, MemLp (fun t => G (w,t)) 8 (volume.restrict (Ioc 0 T))) ∧
    TendstoInMeasure P (fun J => asTimeLp (volume.restrict (Ioc 0 T)) 8
      (dualCut H D c q J)) atTop (asTimeLp (volume.restrict (Ioc 0 T)) 8 G)

omit [IsProbabilityMeasure P] in
theorem dualWick_iff (he : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D t w) (c : ℝ) (q : ℕ) :
    DualWick H P D c q G ↔ ProcessWick P Y c q G := by
  have he' (T : ℝ) (J : ℕ) :
      asTimeLp (volume.restrict (Ioc 0 T)) 8 (dualCut H D c q J) =ᵐ[P]
      asTimeLp (volume.restrict (Ioc 0 T)) 8 (wickField H (-1) (-(1/8)) c q J ∘ Y.base) := by
    filter_upwards [he] with w hw
    have hx : (fun t => dualCut H D c q J (w,t)) =
        (fun t => (wickField H (-1) (-(1/8)) c q J ∘ Y.base) (w,t)) := by
      funext t
      simp only [dualCut,← hw _ (le_max_left 0 t),FieldVersions.asDual,Function.comp_apply,
        Homeomorph.symm_apply_apply,modes_little H zero_le_one,wickField,FieldVersions.base,
        FieldVersions.state,max_eq_right (le_max_left 0 t)]
    unfold asTimeLp
    rw [hx]
  exact ⟨fun h => ⟨h.1,fun T ht => ⟨(h.2 T ht).1,TendstoInMeasure.congr (he' T)
      EventuallyEq.rfl (h.2 T ht).2⟩⟩,
    fun h => ⟨h.1,fun T ht => ⟨(h.2 T ht).1,TendstoInMeasure.congr (fun J => (he' T J).symm)
      EventuallyEq.rfl (h.2 T ht).2⟩⟩⟩

end Kawasaki

