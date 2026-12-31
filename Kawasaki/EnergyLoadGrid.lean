import Kawasaki.EnergyShiftDissipation
import Kawasaki.EnergyDense

/-! Choose the higher resolutions so the error vanishes and all three noise controls hold simultaneously. -/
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

def cap (M U : ℝ) := meanLoad M (quadCost*(U+1))

theorem WickTriple.diagonal (hw : WickTriple D φ Z W) (hφ : Tendsto φ atTop atTop)
    (hU : ‖W‖ ≤ U) (M : ℝ) {R : ℕ → ℕ → ℝ} (hr : ∀ m n, 0 ≤ R m n)
    (h : ∀ m, Tendsto (fun n => R m (φ n)) atTop (𝓝 0)) :
    ∃ a : ℕ → ℕ, (∀ j, 2*(j+1) ≤ a j) ∧ Tendsto a atTop atTop ∧
      (∀ j s, NoiseBound ρ D M (cap M U) (a j) (Z s)) ∧
      Tendsto (fun j => R (j+1) (a j)) atTop (𝓝 0) := by
  have he (j : ℕ) : ∃ n, 2*(j+1) ≤ n ∧
      (∀ s, NoiseBound ρ D M (cap M U) n (Z s)) ∧ R (j+1) n ≤ mesh j := by
    obtain ⟨l,ha,hb,hu⟩ := ((hφ.eventually (eventually_ge_atTop (2*(j+1)))).and
      ((hw.noise_bound hφ hU M).and ((h (j+1)).eventually_lt_const (mesh_pos j)))).exists
    exact ⟨φ l,ha,hb,hu.le⟩
  choose a ha hz h' using he
  exact ⟨a,ha,tendsto_atTop_mono (fun j => show j ≤ a j by have := ha j; omega) tendsto_id,
    hz,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds mesh_limit
    (fun j => hr _ _) h'⟩

def upper (C ν A χ B T V : ℝ) :=
  exp (T*loadRate C ν A χ B) * (V + T * loadConst C ν A χ B)

theorem EnhancedEquation.upper_bound (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hd : Dual ρ C) (hn : 0 < ν) (hc : 0 < χ)
    (hz : WickTriple D φ Z W) (hφ : Tendsto φ atTop atTop) (hU : ‖W‖ ≤ U) :
    (∀ s, ‖X s‖^2 ≤ upper C ν A χ (cap M U) T (‖X ⟨0,le_rfl,ht⟩‖^2)) ∧
    ν/4*gradTime ht X T + χ/4*fourthTime ht ρ X T ≤
      upper C ν A χ (cap M U) T (‖X ⟨0,le_rfl,ht⟩‖^2) := by
  obtain ⟨a,ha,ha',hb,he⟩ := hz.diagonal hφ hU M
    (R := fun m n => accum (shiftGap ht D M χ W m n X Z X) T)
    (fun m n => accum_nonneg (shiftGap_nn ht D M hc.le W m n X Z X) T)
    (fun m => hx.shiftGap_limit hz hc hφ m X)
  have hg := tendsto_add_atTop_nat 1
  have hl := hx.cost_limit hn hc (loadRate C ν A χ (cap M U)) (loadConst C ν A χ (cap M U))
    hg ha' he
  have hh := (((light_limit H (unfoldPath ht X 0)).comp hg).add hl).const_mul
    (exp (T*loadRate C ν A χ (cap M U)))
  have hu (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :=
    hx.low_energy hd hn hc.le (Nat.succ_pos j) (ha j) (hb j) hs
  rw [unfold_at ht X (left_mem_Icc.mpr ht)] at hh
  constructor
  · intro s
    have hs := (light_limit H (unfoldPath ht X s)).comp hg
    rw [unfold_eq] at hs
    refine le_of_tendsto_of_tendsto' hs hh fun j => ?_
    have ht' := hu j s s.property
    rw [unfold_eq,unfold_at ht X (left_mem_Icc.mpr ht)] at ht'
    exact (le_add_of_nonneg_right (accum_nonneg (dis_nn ht ρ hn.le hc.le _ _ X) _)).trans ht'
  refine le_of_tendsto_of_tendsto' (hx.energy.dis_limit H hn hc hg ha') hh fun j => ?_
  have ht' := hu j T (right_mem_Icc.mpr ht)
  rw [unfold_at ht X (left_mem_Icc.mpr ht)] at ht'
  exact (le_add_of_nonneg_left (light_nn H _ _)).trans ht'

end Kawasaki.Energy

