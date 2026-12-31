import Kawasaki.EnergyDiskBorel
import Kawasaki.EnergyInnovation

/-! Full support and independence give a deterministic dense set and a common full-measure set of driving paths. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}
variable {ht : 0 ≤ T} {m n l : ℕ} {F : WickMap H} {ψ : ℕ → ℕ} {ω : W}
  {B : RealMode → ℝ → W → ℝ} {Q : ℝ → Rough H} {X : Trajectory T}
attribute [local instance] factSixteen factEight

def DiskEvolution {σ : ℝ} (E : Evolution H M D ν A χ σ T) (ψ : ℕ → ℕ) :=
  ∀ᵐ w ∂E.Q, ∀ j, E.G.diskKey ψ (E.N.pt j) w

theorem disk_evolution [IsProbabilityMeasure P] (ht : 0 ≤ T)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ)
    (h : StationarySolution P Y M a d ν A χ U V)
    (hp : (P.map (position Y 0)).IsOpenPosMeasure) {δ : ℕ → ℕ} (hδ : StrictMono δ) :
    ∃ (E : Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) T) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ DiskEvolution E (δ ∘ ψ) ∧ RestartLaw P Y.history (position Y) E := by
  obtain ⟨C,hC⟩ := dual_exists H
  have hw := on_window h.toFieldSolution.martingaleSolution ht
  obtain ⟨φ,hφ,he,hr⟩ := ready_extract hw strictMono_id
  obtain ⟨B,hb,hdr⟩ := hw.drivers
  let G : Chart H M (wickScale a d ν) ν A χ T := ⟨ht,hν,hc.le,φ,hφ,C,hC⟩
  let Q := P.map (noisePath ht B)
  haveI hq : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map
    (noisePath_meas ht hb).aemeasurable
  rw [position_initial] at hp
  obtain ⟨ψ,hψ,hg⟩ := stationary_disk_control h ha hd hν hc ht he C hδ
  have hk : ∀ᵐ key ∂(P.map (state ∘ Y.initial)).prod Q, G.diskKey (δ ∘ ψ) key.1 key.2 := by
    unfold Q
    rw [← noise_product ht hb hw.start]
    have hm := (state_meas.comp (hw.start.mono (Y.history.le _) le_rfl)).prodMk
      (noisePath_meas ht hb)
    apply (ae_map_iff hm.aemeasurable (G.disk_key_meas (δ ∘ ψ))).mpr
    filter_upwards [input_sample ht he hdr,usable_sample ht hw he hr,hg] with w hi hu hh
    have hpath : G.path (state (Y.initial w)) (noisePath ht B w) = sample T Y w := by
      unfold Chart.path
      exact (congrArg (decode ht H M _ ν A χ G.φ) hi.symm).trans (decode_input ht hν G.seq hu)
    refine ⟨⟨_,hu,hi⟩,?_⟩
    change DiskControl G.ht G.C _ _ _ _ _ _ (viewPath (G.path _ _))
      (selectedCube _ _ _ _ (G.path _ _))
    rw [Function.comp_apply,hpath]
    exact hh
  obtain ⟨N,hN⟩ := net_in (Measure.dense_of_ae (Measure.ae_ae_of_ae_prod hk))
  have hs : ∀ᵐ w ∂Q, ∀ j, G.diskKey (δ ∘ ψ) (N.pt j) w := ae_all_iff.mpr hN
  let E : Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) T :=
    ⟨G,N,Q,hq,⟨W,mW,P,inferInstance,Y.history,B,ht,hb,rfl⟩,
      hs.mono fun _ h' j => (h' j).1⟩
  exact ⟨E,ψ,hψ,hs,restarts E h he hr⟩

end Kawasaki.Energy

