import Kawasaki.EnergyInputLaw

/-! The solution map on the Borel set of recoverable inputs. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}

def viewPath (p : Paths H T) : Trajectory T := ⟨_, (loc_cont H).comp p.continuous⟩

theorem viewPath_cont (H : Cutoff ρ) (T : ℝ) : Continuous (viewPath (H := H) (T := T)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (loc_cont H).comp (continuous_fst.eval continuous_snd)

structure Chart (H : Cutoff ρ) (_M _D ν _A χ T : ℝ) where
  ht : 0 ≤ T
  hn : 0 < ν
  hc : 0 ≤ χ
  φ : ℕ → ℕ
  seq : StrictMono φ
  C : ℝ
  dual : Dual ρ C

namespace Chart
variable (G : Chart H M D ν A χ T)

def validKey (x : Phase) (w : Noise T) := (x,w) ∈ legal G.ht H M D ν A χ G.φ
def path (x : Phase) (w : Noise T) := decode G.ht H M D ν A χ G.φ (x,w)
def raw (x : Phase) (w : Noise T) := extend G.ht (G.path x w)
def cube (x : Phase) (w : Noise T) := selectedCube G.ht D χ G.φ (G.path x w)
def traceAt (x : Phase) (w : Noise T) := viewPath (G.path x w)

theorem key_meas (x : Phase) : MeasurableSet {w | G.validKey x w} :=
  (measurable_const.prodMk measurable_id) (legal_meas _ _ _ _ _ _ G.hn G.seq)

theorem path_meas : Measurable (Function.uncurry G.path) :=
  decode_meas G.ht H M D A χ G.hn G.seq

theorem trace_meas : Measurable (Function.uncurry G.traceAt) :=
  (viewPath_cont H T).measurable.comp G.path_meas

theorem trace_eq (x : Phase) (w : Noise T) (r : Window T) :
    G.traceAt x w r = loc (G.raw x w r) := by rw [raw,at_window]; rfl

theorem ready (h : G.validKey x w) : Ready M D χ T G.φ (G.raw x w) (G.cube x w) :=
  usable_ready G.ht (decode_legal G.ht h).1

theorem initial (h : G.validKey x w) : loc (G.raw x w 0) = x :=
  congrArg Prod.fst (decode_legal G.ht h).2

theorem observe (h : G.validKey x w) (i : RealMode) (r : Window T) :
    obs ν A χ i (G.raw x w) (G.cube x w) r = w i r :=
  (readNoise_eq G.ht (decode_legal G.ht h).1.1 ν A i r).symm.trans
    (congrArg (fun k => k.2 i r) (decode_legal G.ht h).2)

theorem reconstruct {p : Paths H T} (h : p ∈ usable G.ht H M D χ G.φ)
    (he : input G.ht D ν A χ G.φ p = (x,w)) :
    G.validKey x w ∧ G.traceAt x w = viewPath p := by
  refine ⟨⟨_,h,he⟩,congrArg viewPath ?_⟩
  rw [path,← he]
  exact decode_input G.ht G.hn G.seq h

end Chart
end Kawasaki.Energy

