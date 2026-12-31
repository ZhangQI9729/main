import Kawasaki.EnergyDyadicSchedule

/-! Exact change of measure for any real multiple of a dyadic predictable integrand. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}


theorem Adds.scale {β : ℝ → Phase} {v' : Noise T} (ha : Adds w (w+v') β) (u : ℝ) :
    Adds w (w+u • v') (u • β) := by
  intro i r
  have hh := ha i r
  simp only [Pi.add_apply,ContinuousMap.add_apply,add_sub_cancel_left] at hh
  simp only [Pi.add_apply,ContinuousMap.add_apply,Pi.smul_apply,ContinuousMap.smul_apply,
    add_sub_cancel_left,smul_eq_mul,lp.coeFn_smul,hh]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => mul_left_comm _ _ _

theorem Adds.unique {β : ℝ → Phase} {v' : Noise T} (ha : Adds w (w+v) β)
    (ha' : Adds w (w+v') β) : v = v' := by
  funext i
  ext1 r
  simpa only [Pi.add_apply,ContinuousMap.add_apply,add_sub_cancel_left] using
    (ha i r).trans (ha' i r).symm

theorem Adds.start {β : ℝ → Phase} (ht : 0 ≤ T) (ha : Adds w (w+v) β) (i : RealMode) :
    v i ⟨0,le_rfl,ht⟩ = 0 := by
  simpa [timeLaw] using ha i ⟨0,le_rfl,ht⟩

def ShiftFormula (Q : Measure (Noise T)) (σ : ℝ) (b : Noise T → ℝ → Phase)
    (S : Noise T → ℝ) (U : Noise T → Noise T) :=
  ∀ u : ℝ, Weighted Q id (fun w => w + u • U w)
    (fun w => ENNReal.ofReal (itoDensity u (S w) (action T (b w)/σ)))

theorem DyadicIto.shift [IsProbabilityMeasure Q] (ht : 0 ≤ T)
    (g : DyadicIto Q σ R n ⟨0,le_rfl,ht⟩ h b S) (hQ : Wiener T σ Q) (hσ : 0 < σ)
    (hR : 0 ≤ R) :
    ∃ U, Measurable U ∧ (∀ w, Adds w (w+U w) (b w)) ∧ ShiftFormula Q σ b S U := by
  obtain ⟨P,hP,_⟩ := g.schedule ht hQ hσ hR 1
  have ha (w) : Adds w (w+P.U w) (b w) := by
    simpa only [hP,one_smul] using P.acts w
  refine ⟨P.U,P.mu,ha,fun u => ?_⟩
  obtain ⟨A,hA,hL⟩ := g.schedule ht hQ hσ hR u
  have he (w) : A.U w = u • P.U w := by
    have hh := A.acts w
    rw [hA] at hh
    exact hh.unique ((ha w).scale u)
  exact A.weighted.congr EventuallyEq.rfl (ae_of_all _ fun w => congrArg (w + ·) (he w))
    (ae_of_all _ hL)

end Kawasaki.Energy

