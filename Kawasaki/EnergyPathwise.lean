import Kawasaki.EnergyDifferential

/-! Pathwise uniqueness in the finite-energy class for both equations. -/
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

theorem Solves.diagonal (hx : Solves ht ρ M D ν A χ φ p w X)
    (hy : Solves ht ρ M D ν A χ φ q w Y) (hc : 0 ≤ χ) (hφ : Tendsto φ atTop atTop)
    (hk : BaseCap C ν A χ D T φ P K) :
    ∃ b : ℕ → ℕ, (∀ j, 2*(j+1) ≤ b j) ∧
      (∀ j, accum (fun t => baseRate C ν A χ D (b j) (P t)) T ≤ K) ∧
      Tendsto (fun j => accum (workGap ht ρ D M χ φ (j+1) (b j) X Y) T) atTop (𝓝 0) := by
  have he (j : ℕ) : ∃ n, 2*(j+1) ≤ n ∧
      accum (fun t => baseRate C ν A χ D n (P t)) T ≤ K ∧
      accum (workGap ht ρ D M χ φ (j+1) n X Y) T ≤ mesh j := by
    obtain ⟨l,ha,hb,hu⟩ := ((hφ.eventually (eventually_ge_atTop (2*(j+1)))).and
      (hk.and ((hx.workGap_limit hy hc (j+1)).eventually_lt_const (mesh_pos j)))).exists
    exact ⟨φ l,ha,hb,hu.le⟩
  choose b hb hk' h' using he
  exact ⟨b,hb,hk',tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds mesh_limit
    (fun j => accum_nonneg (workGap_nn _ _ _ _ hc _ _ _ _ _) _) h'⟩

theorem Solves.unique (hx : Solves ht ρ M D ν A χ φ p w X)
    (hy : Solves ht ρ M D ν A χ φ p w Y) (hd : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hφ : Tendsto φ atTop atTop) (hp : Ready M D χ T φ P Q)
    (he : ∀ s, unfoldPath ht Z s = loc (P s))
    (hX : Spends ht ρ ν χ (X-Z) B) (hY : Spends ht ρ ν χ (Y-Z) B') :
    X = Y := by
  obtain ⟨K,hK⟩ := hp.cap C A hn
  obtain ⟨b,hb,hk,hw⟩ := hx.diagonal hy hc hφ hK
  have hr (j) := hX.pair_bound hY hn hc hp.cont (by have := hb j; omega : 0 < b j) (hk j)
  have hb' : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ b j by have := hb j; omega) tendsto_id
  have hl := hX.error_limit hY hn hc hp.cont (tendsto_add_atTop_nat 1) hb' hr hw
  have hl' := hl.const_mul (exp (2*(K + multCost C ν χ * (4*(B/ν+B'/ν)))))
  rw [mul_zero] at hl'
  refine ContinuousMap.ext fun s => ?_
  have he := le_of_tendsto_of_tendsto' ((light_limit H (unfoldPath ht (X-Y) s)).comp
    (tendsto_add_atTop_nat 1)) hl' (fun j =>
      hx.low_bound hy hd hn hc (Nat.succ_pos j) (hb j) hp he (hr j) s.property)
  rw [unfold_sub,unfold_eq,unfold_eq] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖X s - Y s‖ = 0))

end Kawasaki.Energy

