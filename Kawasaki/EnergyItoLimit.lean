import Kawasaki.EnergyDyadicCauchy

/-! The Itô integral is an L² limit of actual left-endpoint sums in the given noise coordinates. -/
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


structure ItoIntegral (ht : 0 ≤ T) (Q : Measure (Noise T)) (σ R : ℝ)
    (B : Noise T → ℝ → Phase) (S : Noise T → ℝ) : Prop where
  meas : Measurable S
  lp : MemLp S 2 Q
  approx : ∃ (f : ℕ → Noise T → ℝ → Phase) (V : ℕ → Noise T → ℝ)
    (hv : ∀ n, MemLp (V n) 2 Q),
    (∀ n, DyadicIto Q σ R n ⟨0,le_rfl,ht⟩ ⟨T,ht,le_rfl⟩ (f n) (V n)) ∧
    (∀ w, ∀ᵐ t ∂timeLaw T, Tendsto (fun n => f n w t) atTop (𝓝 (B w t))) ∧
    Tendsto (fun n => (hv n).toLp (V n)) atTop (𝓝 (lp.toLp S))

theorem PredictableControl.ito [IsProbabilityMeasure Q] (g : PredictableControl Q R B)
    (ht : 0 ≤ T) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hR : 0 < R) :
    ∃ S, ItoIntegral ht Q σ R B S := by
  obtain ⟨f,V,hf,hl⟩ := g.sequence ht hR σ
  have hv (n) := ((hf n).isometry ht hQ hσ hR.le).1
  obtain ⟨S,hS⟩ := cauchySeq_tendsto_of_complete (dyadic_cauchy (ht := ht) hf hl hQ hσ hR.le hv)
  refine ⟨S,(Lp.stronglyMeasurable S).measurable,Lp.memLp S,f,V,hv,hf,hl,?_⟩
  rwa [Lp.toLp_coeFn]

theorem ItoIntegral.subsequence (g : ItoIntegral ht Q σ R B S) :
    ∃ (f : ℕ → Noise T → ℝ → Phase) (V : ℕ → Noise T → ℝ) (k : ℕ → ℕ),
      (∀ n, DyadicIto Q σ R (k n) ⟨0,le_rfl,ht⟩ ⟨T,ht,le_rfl⟩ (f n) (V n)) ∧
      (∀ w, ∀ᵐ t ∂timeLaw T, Tendsto (fun n => f n w t) atTop (𝓝 (B w t))) ∧
      ∀ᵐ w ∂Q, Tendsto (fun n => V n w) atTop (𝓝 (S w)) := by
  obtain ⟨f,V,hv,hf,hl,ht'⟩ := g.approx
  have hm := TendstoInMeasure.congr (fun i => (hv i).coeFn_toLp) g.lp.coeFn_toLp
    (tendstoInMeasure_of_tendsto_Lp ht')
  obtain ⟨k,hk,he⟩ := hm.exists_seq_tendsto_ae
  exact ⟨f ∘ k,V ∘ k,k,fun n => hf (k n),fun w => (hl w).mono fun _ h =>
    h.comp hk.tendsto_atTop,he⟩

end Kawasaki.Energy

