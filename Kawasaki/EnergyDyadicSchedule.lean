import Kawasaki.EnergyDyadicAction

/-! Shift a whole predictable dyadic schedule by an arbitrary real multiple. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}


theorem itoDensity_pos (u X A : ℝ) : 0 < itoDensity u X A := exp_pos _

theorem rectangle_scale (l h : Window T) (p : Phase) (u : ℝ) :
    rectangle l h (u • p) = u • rectangle l h p := by
  funext s
  by_cases hs : s ∈ Ioc l.val h.val <;> simp [rectangle,hs]

theorem DyadicIto.append (g : DyadicIto Q σ R n l h b S)
    (hQ : Wiener T σ Q) (hσ : 0 < σ) (u : ℝ) (P : Schedule Q σ (|u| * R) l) :
    ∃ P' : Schedule Q σ (|u| * R) h,
      (∀ w, P'.control w = P.control w + u • b w) ∧
      (∀ w, P'.L w = P.L w * ENNReal.ofReal (itoDensity u (S w) (action T (b w)/σ))) := by
  induction g with
  | @step l h hl d =>
    refine ⟨P.next (d.scale u) hQ hσ hl,fun w => ?_,fun w => ?_⟩
    · exact congrArg (P.control w + ·) (rectangle_scale l h (d.value w) u)
    exact congrArg (P.L w * ·) (d.likelihood_scale hl σ u w)
  | join ga gb ha hb =>
    obtain ⟨P₁,hc₁,hl₁⟩ := ha P
    obtain ⟨P₂,hc₂,hl₂⟩ := hb P₁
    refine ⟨P₂,fun w => ?_,fun w => ?_⟩
    · rw [hc₂,hc₁,Pi.add_apply,smul_add,add_assoc]
    rw [hl₂,hl₁,ga.action_add gb,add_div,Pi.add_apply,itoDensity_add,
      ENNReal.ofReal_mul (itoDensity_pos _ _ _).le,mul_assoc]

theorem DyadicIto.schedule [IsProbabilityMeasure Q] (ht : 0 ≤ T)
    (g : DyadicIto Q σ R n ⟨0,le_rfl,ht⟩ h b S) (hQ : Wiener T σ Q) (hσ : 0 < σ)
    (hR : 0 ≤ R) (u : ℝ) :
    ∃ P : Schedule Q σ (|u| * R) h, (∀ w, P.control w = u • b w) ∧
      (∀ w, P.L w = ENNReal.ofReal (itoDensity u (S w) (action T (b w)/σ))) := by
  obtain ⟨P,hc,hl⟩ := g.append hQ hσ u (Schedule.empty Q σ ht (mul_nonneg (abs_nonneg _) hR))
  exact ⟨P,fun w => (hc w).trans (zero_add _),fun w => (hl w).trans (one_mul _)⟩

end Kawasaki.Energy

