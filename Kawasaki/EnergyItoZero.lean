import Kawasaki.EnergyStopBound

/-! The degenerate case of the predictable integral, needed also for zero initial direction. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}

variable {ht : 0 ≤ T} {B : Noise T → ℝ → Phase}
    {f : ℕ → Noise T → ℝ → Phase} {V : ℕ → Noise T → ℝ} {Y : ℕ → Noise T → Noise T}


theorem DyadicIto.zero (Q : Measure (Noise T)) (σ : ℝ) (hl : l ≤ h)
    (hR : 0 ≤ R) (n : ℕ) : DyadicIto Q σ R n l h 0 0 := by
  let d : Decision Q l R :=
    ⟨fun _ => 0,fun _ => 0,measurable_const,Past.const _ _ _,fun _ => sparse_zero,
      fun _ => by simpa using hR⟩
  have h₁ : (fun w => rectangle l h (d.value w)) = 0 := by
    ext w t
    by_cases ht : t ∈ Ioc l.val h.val <;> simp [rectangle,ht,d,Decision.value]
  have h₂ : d.itoSum σ h = 0 := by
    funext w
    simp [d,Decision.itoSum,Decision.value,score]
  have e := DyadicIto.step (σ := σ) hl d
  rw [h₁,h₂] at e
  exact e.refine_to (Nat.zero_le n)

theorem PredictableControl.ito_nonneg [IsProbabilityMeasure Q] (g : PredictableControl Q R B)
    (ht : 0 ≤ T) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hR : 0 ≤ R) :
    ∃ S, ItoIntegral ht Q σ R B S := by
  rcases hR.eq_or_lt with he|he
  · have hb : B = 0 := funext fun w => funext fun t =>
      norm_le_zero_iff.mp ((g.bound w t).trans he.ge)
    rw [hb]
    refine ⟨0,measurable_const,MemLp.zero,fun _ => 0,fun _ => 0,fun _ => MemLp.zero,
      fun n => DyadicIto.zero Q σ (show (⟨0,le_rfl,ht⟩ : Window T) ≤ ⟨T,ht,le_rfl⟩ from ht) hR n,
      fun _ => ae_of_all _ fun _ => tendsto_const_nhds,tendsto_const_nhds⟩
  exact g.ito ht hQ hσ he

end Kawasaki.Energy

