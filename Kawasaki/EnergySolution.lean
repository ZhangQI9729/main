import Kawasaki.EnergyReference

/-! Reference independence, existence and uniqueness from every point of H⁻¹. -/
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

theorem EnergySolution.relative (hx : EnergySolution ht H M D ν A χ φ p w X)
    (hz : Reference ht H M D ν A χ φ w Z) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hφ : StrictMono φ) : FiniteEnergy ht ρ χ (X-Z) := by
  obtain ⟨Y,hy,he⟩ := hx.2
  simpa only [sub_sub_sub_cancel_right] using he.sub (hz.diff hy hn hc hφ) H hc

theorem EnergySolution.unique (hx : EnergySolution ht H M D ν A χ φ p w X)
    (hy : EnergySolution ht H M D ν A χ φ p w Y) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hφ : StrictMono φ) : X = Y := by
  obtain ⟨Z,hz,he⟩ := hx.2
  obtain ⟨_,hs⟩ := he.spends H hn hc
  obtain ⟨_,hs'⟩ := (hy.relative hz hn hc hφ).spends H hn hc
  obtain ⟨_,hd⟩ := dual_exists H
  obtain ⟨_,_,hr,hl,_⟩ := hz
  exact hx.1.unique hy.1 hd hn hc hφ.tendsto_atTop hr hl hs hs'

theorem Chart.energy (G : Chart H M D ν A χ T) (N : Net)
    (hw : N.Works G w) (p : Phase) :
    EnergySolution G.ht H M D ν A χ G.φ p w (G.flow N p w) := by
  let L := ‖p‖^2+‖N.pt 0‖^2+1
  have hp : ‖p‖^2 < L := by unfold L; linarith [sq_nonneg ‖N.pt 0‖]
  have hz : ‖N.pt 0‖^2 < L := by unfold L; linarith [sq_nonneg ‖p‖]
  obtain ⟨K,hK⟩ := (G.eventual_good (hw 0)).exists
  refine ⟨G.solves N hw p,G.flow N (N.pt 0) w,?_,
    (G.flow_spends N hw hK hp hz).finite H G.hn G.hc⟩
  refine ⟨_,_,G.ready (hw 0),?_,G.observe (hw 0)⟩
  rw [G.flow_eq N hw (hw 0)]
  exact fun _ => rfl

theorem Evolution.all_starts {σ : ℝ} (E : Evolution H M D ν A χ σ T) :
    ∀ᵐ w ∂E.Q, ∀ (p : Phase) (X : Trajectory T),
      EnergySolution E.G.ht H M D ν A χ E.G.φ p w X ↔ X = E.run p w := by
  filter_upwards [E.works] with w hw p X
  exact ⟨fun hx => hx.unique (E.G.energy E.N hw p) E.G.hn E.G.hc E.G.seq,
    fun he => he.symm ▸ E.G.energy E.N hw p⟩

end Kawasaki.Energy

