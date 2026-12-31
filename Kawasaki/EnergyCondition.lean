import Kawasaki.EnergyInnovation

/-! Conditional expectation of a bounded Borel future test. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction
variable {X : ℝ → W → Phase} {E : Evolution H M D ν A χ σ T}
  {μ : Measure Phase} {Φ : ProbabilityMeasure Spectrum}
variable [IsProbabilityMeasure P]

theorem innovation_average [SFinite Q] {Z : W → ℝ} {R : W → Phase} {B : W → Noise T}
    (hz : Measurable Z) (hr : Measurable R) (hb : Measurable B) (hl : P.map B = Q)
    (hi : IndepFun (fun w => (Z w,R w)) B P) {g : Phase × Noise T → ℝ} (hg : Measurable g)
    (hz' : ∀ w, ‖Z w‖ ≤ K) (hg' : ∀ p, ‖g p‖ ≤ L) :
    (∫ w, Z w * g (R w,B w) ∂P) = ∫ w, Z w * (∫ u, g (R w,u) ∂Q) ∂P := by
  let F (p : (ℝ × Phase) × Noise T) := p.1.1 * g (p.1.2,p.2)
  let D (w : W) := (Z w,R w)
  have hm : Measurable D := hz.prodMk hr
  have hf : Measurable F := measurable_fst.fst.mul
    (hg.comp (measurable_fst.snd.prodMk measurable_snd))
  have he := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hb.aemeasurable).mp hi
  rw [hl] at he
  have hF : Integrable F ((P.map D).prod Q) := by
    rw [← he,integrable_map_measure hf.aestronglyMeasurable (hm.prodMk hb).aemeasurable]
    apply Integrable.of_bound (hf.comp (hm.prodMk hb)).aestronglyMeasurable (K*L)
    exact ae_of_all _ fun w => (norm_mul (Z w) (g (R w,B w))).trans_le
      (mul_le_mul (hz' w) (hg' _) (norm_nonneg _) ((norm_nonneg _).trans (hz' w)))
  have hh := integral_map (μ := P) (hm.prodMk hb).aemeasurable hf.aestronglyMeasurable
  rw [he,integral_prod _ hF,integral_map hm.aemeasurable hF.integral_prod_left.aestronglyMeasurable] at hh
  exact hh.symm.trans (integral_congr_ae (ae_of_all _ fun w =>
    integral_const_mul (Z w) (fun u => g (R w,u))))

theorem RestartLaw.conditional (h : RestartLaw P 𝓕 X E) (hs : 0 ≤ s)
    (hx : Measurable[𝓕 s] (X s)) {Z : W → ℝ} (hz : Measurable[𝓕 s] Z)
    (hz' : ∀ w, ‖Z w‖ ≤ K) {f : Phase → ℝ} (hf : Measurable f) (hf' : ∀ x, ‖f x‖ ≤ L) :
    (∫ w, Z w * f (X (s+T) w) ∂P) =
      ∫ w, Z w * (∫ y, f y ∂E.transition (X s w)) ∂P := by
  obtain ⟨B,hb,hl,hi,he⟩ := h s hs
  simp_rw [E.test hf]
  apply Eq.trans _ (innovation_average (hz.mono (𝓕.le s) le_rfl) (hx.mono (𝓕.le s) le_rfl)
    hb hl (hi _ _ (hz.prodMk hx)) (hf.comp (E.G.last_meas E.N)) hz' (fun _ => hf' _))
  apply integral_congr_ae
  filter_upwards [he] with w hw
  exact congrArg (fun z => Z w * f z) (hw ⟨T,E.G.ht,le_rfl⟩).symm

end Kawasaki.Energy

