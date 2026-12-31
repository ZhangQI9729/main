import Kawasaki.EnergyOUValue

/-! The OU innovation has independent real coordinates of exactly the increment variances, for the original driving law. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A M T D C K L t : ℝ}
  {ht : 0 ≤ T} {X Y : Trajectory T} {p q : Phase} {i : RealMode} {n : ℕ}
  {w v : Noise T} {φ : ℕ → ℕ}
  {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m} {B : RealMode → ℝ → W → ℝ} {σ : ℝ} {G : ℝ → ℝ}

def ouInput (ht : 0 ≤ T) (ν A : ℝ) (w : Noise T) (i : RealMode) :=
  scalarResponse ht ν A i (w i)

theorem ouInput_meas (ht : 0 ≤ T) (ν A : ℝ) : Measurable (ouInput ht ν A) :=
  measurable_pi_lambda _ fun i => (scalarResponse_meas ht ν A i).comp
    (measurable_pi_lambda _ fun l => (continuous_eval_const l).measurable.comp (measurable_pi_apply i))

def ouProduct (a d ν A T : ℝ) :=
  Measure.infinitePi (fun i => gaussianReal 0 (OU.incrementVar a d ν A T i).toNNReal)

theorem Evolution.ou_innovation (E : Evolution H M D ν A 0 (1/(a*d^2)) T)
    (ha : 0 < a) (hd : 0 < d) :
    E.Q.map (ouInput E.G.ht ν A) = ouProduct a d ν A T := by
  obtain ⟨W,m,P,hP,𝓕,B,ht,hb,he⟩ := E.wiener
  let F (i : RealMode) (w : W) := scalarResponse ht ν A i (fun l => B i l w)
  have hm (i) : Measurable (F i) :=
    (scalarResponse_meas ht ν A i).comp (measurable_pi_lambda _ (hb.read_meas i))
  have hk : iIndepFun F P := hb.independent.comp (scalarResponse ht ν A) (scalarResponse_meas ht ν A)
  have hx := E.all_starts
  rw [he] at hx
  have hh := ae_of_ae_map (noisePath_meas ht hb).aemeasurable hx
  have hv : ∀ᵐ w ∂P, ouInput ht ν A (noisePath ht B w) = fun i => F i w := by
    filter_upwards [noisePath_eval ht hb] with w hw
    exact funext fun i => congrArg (scalarResponse ht ν A i) (funext (hw i))
  have hl (i) : P.map (F i) = gaussianReal 0 (OU.incrementVar a d ν A T i).toNNReal := by
    apply OU.Transform.law _ (hm i) (OU.incrementVar_nonneg ha hd ht _ _ _)
    apply OU.convolution_law (hb.diag i) ht (OU.damping ν A i)
    filter_upwards [noisePath_eval ht hb,hh,hv] with w hw h₁ h₂
    have hy := ((h₁ 0 _).mpr rfl).1
    have hg := hy.convolution i (G := fun t => B i t w) (hw i)
    have h₃ := congrFun h₂ i
    change scalarResponse ht ν A i (noisePath ht B w i) = F i w at h₃
    rw [← h₃,hy.ou_value]
    exact hg
  rw [he,Measure.map_map (ouInput_meas _ _ _) (noisePath_meas ht hb),Function.comp_def,
    Measure.map_congr hv,(iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hk]
  simp only [hl,ouProduct]

end Kawasaki.Energy

