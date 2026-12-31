import Kawasaki.EnergyModeIntegral

/-! Uniform continuity of the Wick cutoffs along the entire flow on bounded balls. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}
namespace Chart
variable (G : Chart H M D ν A χ T) (N : Net)

def obsCube (i : RealMode) (x : Phase) (w : Noise T) (n : ℕ) :=
  cubicPath G.ht ρ D M (G.φ n) i (G.flow N x w)

theorem obsCube_cont (i : RealMode) (x : Phase) (w : Noise T) (n : ℕ) :
    Continuous (G.obsCube N i x w n) := cubicPath_cont _ _ _ _ _ _ _

theorem spends_ref (hw : N.Works G w) (hg : w ∈ G.good z K)
    (hz : ‖z‖^2 < L) (hx : ‖x‖^2 < L) :
    Spends G.ht ρ ν χ (G.flow N x w - G.flow N z w) (G.price K L * (4*L)) := by
  apply (G.flow_spends N hw hg hx hz).mono
  have h := sq_nonneg (‖x‖-‖z‖)
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x z) 2).trans (by nlinarith))
    (G.price_pos K L).le

theorem cubic_uniform (hw : N.Works G w) (hg : w ∈ G.good z K) (hz : ‖z‖^2 < L)
    (hc : 0 < χ) (i : RealMode) :
    ∃ ω : ℝ → ℝ, Continuous ω ∧ ω 0 = 0 ∧ ∀ᶠ n in atTop,
      ∀ x y : Phase, ‖x‖^2 < L → ‖y‖^2 < L →
      ∫ t, |G.obsCube N i x w n t-G.obsCube N i y w n t| ∂timeLaw T ≤ ω (dist x y) := by
  obtain ⟨C,hC⟩ := test_bound H
  have hr := G.ready hg.1
  have he : ∀ s, unfoldPath G.ht (G.flow N z w) s = loc (G.raw z w s) := by
    rw [G.flow_eq N hw hg.1]; intro s; rfl
  have hf : Continuous (fun s => fieldSize (G.raw z w s)) := by
    exact continuous_const.mul (continuous_const.mul hr.cont.norm)
  obtain ⟨P,hP⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨U,hU⟩ := hr.sq
  let B := G.price K L * (4*L)
  let Q := panelLimit T P U ν χ B
  let ω (r : ℝ) := testFactor C i * (√(2*((G.price K L*r^2)/ν))*√Q)
  refine ⟨ω,by unfold ω; fun_prop,by simp [ω],?_⟩
  filter_upwards [hU,G.seq.tendsto_atTop.eventually (eventually_gt_atTop 0),
    G.seq.tendsto_atTop.eventually (Reversal.eventual_cut i)] with n hn hn' hi x y hx hy
  rw [dist_eq_norm]
  exact hC.integrated hr.cont hr.mass he (fun s hs => (le_abs_self _).trans (hP s hs)) hn
    (G.spends_ref N hw hg hz hx) (G.spends_ref N hw hg hz hy)
    (G.flow_spends N hw hg hx hy) G.hn hc hn' (cut_subset (by omega) hi)

end Chart

end Kawasaki.Energy

