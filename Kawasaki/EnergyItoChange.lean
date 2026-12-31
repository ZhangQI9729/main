import Kawasaki.EnergyDensitySquare

/-! The predictable shift identity on the full Wiener path space, including stopped controls. -/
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


theorem DyadicIto.shift_integrated [IsProbabilityMeasure Q] (ht : 0 ≤ T)
    (g : DyadicIto Q σ R n ⟨0,le_rfl,ht⟩ h b S) (hQ : Wiener T σ Q) (hσ : 0 < σ)
    (hR : 0 ≤ R) : ShiftFormula Q σ b S (fun w => integratedSignal ht (b w)) := by
  obtain ⟨U,_,ha,hu⟩ := g.shift ht hQ hσ hR
  have he : U = fun w => integratedSignal ht (b w) :=
    funext fun w => (ha w).unique (integratedSignal_adds ht (g.lp w) w)
  rwa [← he]

theorem ItoIntegral.shift [IsProbabilityMeasure Q] (g : ItoIntegral ht Q σ R B S)
    (hB : PredictableControl Q R B) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hR : 0 ≤ R) :
    ShiftFormula Q σ B S (fun w => integratedSignal ht (B w)) := by
  obtain ⟨f,V,k,hf,hl,hv⟩ := g.subsequence
  have hw (n) := (hf n).shift_integrated ht hQ hσ hR
  have hn (n) := (hw n).normalized (hf n).meas (hf n).control_meas hσ (hf n).action_bound
  intro u
  let L := fun n w => itoDensity u (V n w) (action T (f n w)/σ)
  let D := fun w => itoDensity u (S w) (action T (B w)/σ)
  have hm (n) : Measurable (L n) := itoDensity_meas u (hf n).meas (hf n).control_meas
  have hd : Measurable D := itoDensity_meas u g.meas hB.meas
  have hp (n w) : 0 ≤ L n w := (itoDensity_pos _ _ _).le
  have hlim : ∀ᵐ w ∂Q, Tendsto (fun n => L n w) atTop (𝓝 (D w)) := by
    filter_upwards [hv] with w h
    have he := action_limit (fun n => (hf n).lp w) (fun n => (hf n).bound w) (hl w)
    exact ((itoDensity_cont u).tendsto _).comp (h.prodMk_nhds (he.div_const σ))
  obtain ⟨hi,he⟩ := normalized_limit hm hp (fun n => (hn n).int u)
    (fun n => (hn n).mass u) (fun n => (hn n).square u) hd hlim
  exact weighted_limit (fun n => hw n u)
    (fun n => measurable_id.add (measurable_const.smul
      (integratedSignal_meas ht (hf n).control_meas)))
    (measurable_id.add (measurable_const.smul (integratedSignal_meas ht hB.meas)))
    hm hp (fun n => (hn n).int u) hd (fun _ => (itoDensity_pos _ _ _).le) hi he hlim
    (ae_of_all _ fun w => tendsto_const_nhds.add (tendsto_const_nhds.smul
      (integratedSignal_limit ht (fun n => (hf n).lp w) (fun n => (hf n).bound w)
        (hB.lp w) (hB.bound w) (hl w))))

theorem ItoIntegral.normalized [IsProbabilityMeasure Q] (g : ItoIntegral ht Q σ R B S)
    (hB : PredictableControl Q R B) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hR : 0 ≤ R) :
    NormalizedDensity Q S (fun w => action T (B w)/σ) (T*R^2/σ) :=
  (g.shift hB hQ hσ hR).normalized g.meas hB.meas hσ (hB.energy ht)

end Kawasaki.Energy

