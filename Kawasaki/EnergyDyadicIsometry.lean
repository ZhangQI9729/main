import Kawasaki.EnergyItoVariance

/-! The actual variance of a predictable sum equals its expected energy divided by the Wiener variance. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}


theorem itoDensity_meas (u : ℝ) (hs : Measurable S) (ha : Measurable (Function.uncurry b)) :
    Measurable (fun w => itoDensity u (S w) (action T (b w)/σ)) := by
  have h := action_measurable ha
  unfold itoDensity
  fun_prop

theorem ShiftFormula.normalized [IsProbabilityMeasure Q] (h : ShiftFormula Q σ b S U)
    (hs : Measurable S) (ha : Measurable (Function.uncurry b)) (hσ : 0 < σ)
    (hb : ∀ w, action T (b w) ≤ K) :
    NormalizedDensity Q S (fun w => action T (b w)/σ) (K/σ) := by
  have he (u) : (∫⁻ w, ENNReal.ofReal (itoDensity u (S w) (action T (b w)/σ)) ∂Q) = 1 := by
    simpa using h u (fun _ => 1) measurable_const
  have hp (u) : 0 ≤ᶠ[ae Q] fun w => itoDensity u (S w) (action T (b w)/σ) :=
    ae_of_all _ fun _ => (itoDensity_pos _ _ _).le
  refine ⟨hs,(action_measurable ha).div_const _,
    fun w => ⟨div_nonneg (action_nn _ _) hσ.le,div_le_div_of_nonneg_right (hb w) hσ.le⟩,?_,?_⟩
  · intro u
    exact ⟨(itoDensity_meas _ hs ha).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hp u)).mpr (by rw [he]; simp)⟩
  intro u
  rw [integral_eq_lintegral_of_nonneg_ae (hp u) (itoDensity_meas _ hs ha).aestronglyMeasurable,he]
  simp

theorem DyadicIto.isometry [IsProbabilityMeasure Q] (ht : 0 ≤ T)
    (g : DyadicIto Q σ R n ⟨0,le_rfl,ht⟩ h b S) (hQ : Wiener T σ Q) (hσ : 0 < σ)
    (hR : 0 ≤ R) :
    MemLp S 2 Q ∧ (∫ w, S w ^ 2 ∂Q) = ∫ w, action T (b w) / σ ∂Q := by
  obtain ⟨_,_,_,hs⟩ := g.shift ht hQ hσ hR
  exact (hs.normalized g.meas g.control_meas hσ g.action_bound).isometry

end Kawasaki.Energy

