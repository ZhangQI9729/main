import Kawasaki.EnergyBandPicard

/-! Transfer of the Picard solution to the negative Sobolev space on every interval before exit. -/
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
open scoped NNReal
open Metric
variable {R₀ : ℝ} {F : Modes n × Modes n → Modes n} {v₀ : ℝ → Modes n}

def fromModes (u : ℝ → Modes n) (hu : ContinuousOn u (Icc 0 T)) : Trajectory T :=
  ⟨fun s => synthesize n (u s),(synthesize_cont n).comp
    (continuousOn_iff_continuous_restrict.mp hu)⟩

theorem stopped_change {u : ℝ → Modes n} (hu : ContinuousOn u (Icc 0 T))
    (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n)
    (he : ∀ s ∈ Icc 0 T, HasDerivWithinAt u
      (boundedSpeed R₀ (bandVector ρ D M ν A χ n) (coordinates ht n Z) s (u s)) (Icc 0 T) s)
    (t : Window T) (hr : ∀ s ≤ t, ‖fromModes u hu s‖ ≤ R₀) (hi : i ∈ cut n) :
    Changes t (fun s => amplitudes (unfoldPath t.property.1 (shorten t.property.2 (fromModes u hu)) s) i)
      (galSpeed t.property.1 ρ D M ν A χ n (shorten t.property.2 (fromModes u hu))
        (diskPath n (shorten t.property.2 Z)) i) := by
  let X := shorten t.property.2 (fromModes u hu)
  let Q := shorten t.property.2 Z
  have hc := (((continuous_apply i).comp amplitudes_cont).comp (unfold_cont t.property.1 X))
  refine Changes.of_derivative hc.continuousOn (galSpeed_cont _ H hn _ _ _ _ _ _ _ _) ?_
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  have hm := Icc_subset_Icc_right t.property.2 hs'
  have hh := (hasDerivWithinAt_pi.mp (he s hm) ⟨i,hi⟩).hasDerivAt
    (Icc_mem_nhds hs.1 (hs.2.trans_le t.property.2))
  have ha : coordinates t.property.1 n X s = u s := by
    rw [coordinates,unfold_at t.property.1 X hs']
    exact analyze_synthesize n (u s)
  have hz : coordinates t.property.1 n Q s = coordinates ht n Z s := by
    unfold coordinates Q
    rw [shorten_eq ht t.property.1 t.property.2 hs']
  have hb : ‖u s‖ ≤ R₀ := ha ▸ by
    rw [coordinates,unfold_at t.property.1 X hs']
    exact (analyze_norm n _).trans (hr (includeTime t.property.2 ⟨s,hs'⟩) hs'.2)
  have hx (r) : InBand n (X r) := synthesize_band _
  rw [← bandVector_eval _ ρ D M ν A χ X Q hx s hi,ha,hz]
  unfold boundedSpeed at hh
  rw [clipModes_eq hb] at hh
  refine (hh.const_mul _).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr'
  rw [unfold_at t.property.1 X (Ioo_subset_Icc_self hr'),amplitudes]
  exact congrArg (√(rate i) * ·) (synthesize_keep (u r) hi)

end Kawasaki.Energy

