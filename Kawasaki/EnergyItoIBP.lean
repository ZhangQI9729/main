import Kawasaki.EnergyLikelihoodSlope

/-! One-sided integration by parts for the actual predictable shift of the Wiener coordinates. -/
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
variable {F G : Noise T → ℝ} {D : Set ℝ}


theorem ItoIntegral.expectation [IsProbabilityMeasure Q] (g : ItoIntegral ht Q σ R B S)
    (hB : PredictableControl Q R B) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hR : 0 ≤ R)
    (hf : Measurable F) (u : ℝ) :
    (∫ w, itoDensity u (S w) (action T (B w)/σ) *
      F (w+u • integratedSignal ht (B w)) ∂Q) = ∫ w, F w ∂Q :=
  ((g.shift hB hQ hσ hR) u).integral
    (measurable_id.add (measurable_const.smul (integratedSignal_meas ht hB.meas)))
    (itoDensity_meas _ g.meas hB.meas) (fun _ => (itoDensity_pos _ _ _).le) hf

theorem ItoIntegral.ibp [IsProbabilityMeasure Q] (g : ItoIntegral ht Q σ R B S)
    (hB : PredictableControl Q R B) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hR : 0 ≤ R)
    (hD : D = Ioi 0 ∨ D = Iio 0)
    (hf : Measurable F) (hb : ∀ w, |F w| ≤ K)
    (hl : ∀ᵐ w ∂Q, ∀ t : ℝ, |t| ≤ 1 → |F (w+t • integratedSignal ht (B w)) - F w| ≤ |t| * L)
    (hd : ∀ᵐ w ∂Q, HasDerivWithinAt (fun t : ℝ => F (w+t • integratedSignal ht (B w)))
      (G w) D 0) :
    Integrable G Q ∧ (∫ w, G w ∂Q) = ∫ w, S w * F w ∂Q := by
  have hd₀ : (0:ℝ) ∉ D := by rcases hD with rfl|rfl <;> simp
  have hn : NeBot (𝓝[D] (0:ℝ)) := by rcases hD with rfl|rfl <;> infer_instance
  have hu : UniqueDiffWithinAt ℝ D 0 := by
    rcases hD with rfl|rfl
    · exact uniqueDiffWithinAt_Ioi _
    exact uniqueDiffWithinAt_Iio _
  let A := fun w => action T (B w)/σ
  let V := fun (t : ℝ) (w : Noise T) => w+t • integratedSignal ht (B w)
  let H := fun (t : ℝ) (w : Noise T) => itoDensity t (S w) (A w) * F (V t w)
  have he := g.normalized hB hQ hσ hR
  have hi (t) : Integrable (H t) Q := weighted_int (Y := V t) (F := F) (he.int t)
    (measurable_id.add (measurable_const.smul (integratedSignal_meas ht hB.meas))) hf hb
  have hp (w) : V 0 w = w := by simp [V]
  have hh := ((he.exponential (by norm_num : (0:ℝ) ≤ 2)).mul_const K).add (integrable_const L)
  have hL : ∀ᵐ w ∂Q, ∀ t : ℝ, |t| ≤ 1 →
      |H t w - H 0 w| ≤ |t| * (exp (2*(|S w|+A w))*K+L) := by
    filter_upwards [hl] with w hw t ht'
    simp only [H,itoDensity_zero,hp,one_mul]
    exact weighted_slope_bound ht' (S w) (he.bound w).1 (hb _) (hw t ht')
  have hG : ∀ᵐ w ∂Q, HasDerivWithinAt (fun t => H t w) (G w - S w * F w) D 0 := by
    filter_upwards [hd] with w hw
    simpa only [zero_smul,add_zero] using weighted_slope_derivative (S w) (A w) hw
  obtain ⟨hg,hg'⟩ := dominated_slope hd₀ hi hh hL hG
  have hm : (fun t => ∫ w, H t w ∂Q) = fun _ => ∫ w, F w ∂Q :=
    funext (g.expectation hB hQ hσ hR hf)
  rw [hm] at hg'
  have hz := (hg'.derivWithin hu).symm.trans
    ((hasDerivAt_const (0:ℝ) (∫ w, F w ∂Q)).hasDerivWithinAt.derivWithin hu)
  have ha : Integrable (fun w => S w * F w) Q :=
    weighted_int (Y := id) (F := F) (g.lp.integrable (by norm_num)) measurable_id hf hb
  have hg₀ : Integrable G Q := by
    simpa only [Pi.add_def,sub_add_cancel] using hg.add ha
  rw [integral_sub hg₀ ha,sub_eq_zero] at hz
  exact ⟨hg₀,hz⟩

end Kawasaki.Energy

