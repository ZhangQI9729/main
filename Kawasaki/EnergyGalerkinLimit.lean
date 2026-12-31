import Kawasaki.EnergyGalerkinLipschitz
import Kawasaki.EnergyDiskEvolution

/-! A deterministic extension from the dense set to all initial states, with strong path convergence. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

variable {σ : ℝ}

theorem Evolution.disk_limit (E : Evolution H M D ν A χ σ T)
    (hw : ∀ j, E.G.diskKey ψ (E.N.pt j) w) (hc : 0 < χ)
    (hz : LinearReference E.G.ht H M ν w Z)
    (hψ : Tendsto ψ atTop atTop) (hu : ∀ᶠ j in atTop, ‖sharpPowers H D (ψ j) Z‖ ≤ U)
    (p : Phase) :
    Tendsto (fun j => diskRun E.G.ht ρ D M ν A χ (ψ j) p w) atTop (𝓝 (E.run p w)) := by
  obtain ⟨K,hK,hl⟩ := hz.galerkin_lip E.G.hn hc D A U (‖p‖+1)
  have hpos := hψ.eventually (eventually_gt_atTop 0)
  have ht := E.G.flow_limit E.N (w := w) (fun j => (hw j).1) p
  have hh := (E.N.close p).norm.eventually_lt_const (lt_add_one _)
  have hv := ((tendsto_iff_dist_tendsto_zero.mp (E.N.close p)).const_mul K)
  rw [mul_zero] at hv
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨l,hn,h1,h2⟩ := (hh.and ((hv.eventually_lt_const he).and
    (Metric.tendsto_nhds.mp ht _ he))).exists
  let q := E.N.approx l p
  let X (m : ℕ) (r : Phase) := diskRun E.G.ht ρ D M ν A χ (ψ m) r w
  have hq : Tendsto (fun m => X m q) atTop (𝓝 (E.G.traceAt q w)) :=
    E.G.disk_convergence (hw (E.N.idx l p)) hc hψ (hpos.mono fun _ h =>
      hz.diskRun_solution h E.G.hn hc D A q)
  filter_upwards [hu,hpos,Metric.tendsto_nhds.mp hq _ he] with m hm hp h3
  have hx : dist (X m p) (X m q) < ε/3 := by
    rw [dist_comm]
    exact (hl (ψ m) hp hm q p hn.le (lt_add_one _).le).trans_lt h1
  refine (dist_triangle4 _ (X m q) (E.G.traceAt q w) _).trans_lt ?_
  exact (add_lt_add (add_lt_add hx h3) h2).trans_eq (by ring)

theorem DiskEvolution.refine {E : Evolution H M D ν A χ σ T}
    (h : DiskEvolution E φ) (hψ : Tendsto ψ atTop atTop) :
    DiskEvolution E (φ ∘ ψ) :=
  h.mono fun _ hw j => ⟨(hw j).1,(hw j).2.refine hψ⟩

end Kawasaki.Energy

