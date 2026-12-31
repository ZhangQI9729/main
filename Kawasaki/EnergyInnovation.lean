import Kawasaki.EnergyPosition

/-! At every deterministic time the stationary trajectory restarts from
its present state and a random noise independent of the whole past. -/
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

def RestartLaw (P : Measure W) (𝓕 : Filtration ℝ mW) (X : ℝ → W → Phase)
    (E : Evolution H M D ν A χ σ T) :=
  ∀ s : ℝ, 0 ≤ s → ∃ B : W → Noise T,
    Measurable B ∧ P.map B = E.Q ∧
    (∀ (F : Type) [MeasurableSpace F] (Z : W → F), Measurable[𝓕 s] Z → IndepFun Z B P) ∧
    ∀ᵐ w ∂P, ∀ t : Window T, E.run (X s w) (B w) t = X (s+t) w

variable [IsProbabilityMeasure P]

theorem restarts (E : Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) T)
    (h : StationarySolution P Y M a d ν A χ U V)
    (he : Prepared P Y (U ∘ Y.base) (V ∘ Y.base) T (wickScale a d ν) χ E.G.φ)
    (hr : ∀ᵐ w ∂P, Ready M (wickScale a d ν) χ T E.G.φ (trace Y w)
      (cubeChoice χ (V ∘ Y.base) w)) :
    RestartLaw P Y.history (position Y) E := by
  intro s hs
  have ht := E.G.ht
  have hw := on_window h.toFieldSolution.martingaleSolution ht
  obtain ⟨B,hb,hd⟩ := (on_window h.toFieldSolution.martingaleSolution (add_nonneg hs ht)).drivers
  have hm := noisePath_meas ht (future_bracket hs ht hb)
  have hl := E.wiener.law ht (future_bracket hs ht hb)
  refine ⟨_,hm,hl,fun _ _ _ hz => future_indep hs ht hb hz,?_⟩
  have hu := section_ae hs ht h (p := fun p => p ∈ usable ht H M (wickScale a d ν) χ E.G.φ)
    (usable_meas _ _ _ _ _ _) (usable_sample ht hw he hr)
  have hv := E.works
  rw [← hl] at hv
  filter_upwards [hu,reads_future hs ht h he hd,ae_of_ae_map hm.aemeasurable hv] with w hp hn hv' t
  have ha := E.G.reconstruct hp (Prod.ext (section_first hs ht Y w) hn :
    input ht (wickScale a d ν) ν A χ E.G.φ (sectionAt hs T Y w) =
      (position Y s w,noisePath ht (future s B) w))
  rw [Evolution.run,E.G.flow_eq E.N hv' ha.1,ha.2]
  exact section_pos hs ht Y w t

theorem evolution_exists (ht : 0 ≤ T) (hn : 0 < ν) (hc : 0 ≤ χ)
    (h : StationarySolution P Y M a d ν A χ U V)
    (hp : (P.map (position Y 0)).IsOpenPosMeasure) :
    ∃ E : Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) T,
      RestartLaw P Y.history (position Y) E := by
  obtain ⟨C,hC⟩ := dual_exists H
  have hw := on_window h.toFieldSolution.martingaleSolution ht
  obtain ⟨φ,hφ,he,hr⟩ := ready_extract hw strictMono_id
  obtain ⟨B,hb,hd⟩ := hw.drivers
  let G : Chart H M (wickScale a d ν) ν A χ T := ⟨ht,hn,hc,φ,hφ,C,hC⟩
  let Q := P.map (noisePath ht B)
  haveI hq : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map
    (noisePath_meas ht hb).aemeasurable
  rw [position_initial] at hp
  obtain ⟨N,hN⟩ := G.exists_net (μ := P.map (state ∘ Y.initial)) (Q := Q)
    (legal_full ht hn hφ hw he hr hb hd)
  let E : Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) T :=
    ⟨G,N,Q,hq,⟨W,mW,P,inferInstance,Y.history,B,ht,hb,rfl⟩,hN⟩
  exact ⟨E,restarts E h he hr⟩

end Kawasaki.Energy

