import Kawasaki.EnergyDyadicControl

/-! Quadratic cost of a dyadic step and its scaled Cameron–Martin density. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}


theorem action_measurable (hb : Measurable (Function.uncurry b)) :
    Measurable (fun w => action T (b w)) :=
  (hb.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem rectangle_action (hl : l ≤ h) (p : Phase) :
    action T (rectangle l h p) = (h.val-l.val)*‖p‖^2 := by
  have he : (fun t => ‖rectangle l h p t‖^2) =
      (Ioc l.val h.val).indicator (fun _ => ‖p‖^2) := by
    funext t
    by_cases ht : t ∈ Ioc l.val h.val <;> simp [rectangle,ht]
  rw [action,accum,he,integral_indicator measurableSet_Ioc,timeLaw,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left
      (Ioc_subset_Ioc l.property.1 h.property.2),setIntegral_const,
    Real.volume_real_Ioc_of_le (show l.val ≤ h.val from hl),smul_eq_mul]

theorem DyadicIto.action_add (g : DyadicIto Q σ R n l m b₁ S₁)
    (g' : DyadicIto Q σ K k m h b₂ S₂) (w : Noise T) :
    action T ((b₁+b₂) w) = action T (b₁ w) + action T (b₂ w) := by
  have he (t : ℝ) : ‖(b₁+b₂) w t‖^2 = ‖b₁ w t‖^2 + ‖b₂ w t‖^2 := by
    rcases le_or_gt t m.val with ht|ht
    · simp [g'.outside w (fun e => ht.not_gt e.1)]
    simp [g.outside w (fun e => ht.not_ge e.2)]
  simp only [action,accum,he]
  exact integral_add (action_int (g.lp w)) (action_int (g'.lp w))

def itoDensity (u S A : ℝ) := exp (-u*S - u^2*A/2)

theorem itoDensity_add (u S S' A A' : ℝ) : itoDensity u (S+S') (A+A') = itoDensity u S A * itoDensity u S' A' := by
  rw [itoDensity,itoDensity,itoDensity,← exp_add]
  congr 1
  ring

theorem Decision.likelihood_scale (d : Decision Q l R) (hl : l ≤ h) (σ u : ℝ) (w : Noise T) :
    (d.scale u).likelihood σ h w =
      ENNReal.ofReal (itoDensity u (d.itoSum σ h w) (action T (rectangle l h (d.value w))/σ)) := by
  change ENNReal.ofReal (densityStep σ (u • d.value w) (h.val-l.val) (noiseDelta l h w)) = _
  rw [rectangle_action hl,densityStep,score_smul (d.value_sparse w),norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,itoDensity,itoSum]
  congr 2
  ring

end Kawasaki.Energy

