import Kawasaki.GridLpNorm
import Kawasaki.NoiseVariance

/-! l:noise for the critical convolution, in real Lᵖ norms including
the difference from the continuum-variance cutoff. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Auxiliary
variable {ι : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {N : ι → ℕ} {f : ∀ i, Ω i → Grid (N i) → ℝ} {x : ∀ i, Ω i → ℝ}
  {s r : ℝ} {ρ : Plane → ℝ}

theorem hermite_continuous (c : ℝ) (q : ℕ) : Continuous (fun x => H q x c) := by
  induction q using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n h h' =>
    simp only [H]
    exact (continuous_id.mul h').sub (continuous_const.mul h)

theorem grid_cut_continuous (ρ : Plane → ℝ) (n J q : ℕ) (C : ℝ) :
    Continuous (fun f : Grid n → ℝ => gridCutWick ρ q J C f) := by
  refine continuous_pi fun x => (hermite_continuous C q).comp
    (show Continuous (fun f : Grid n → ℝ => gridCut ρ J f x) from ?_)
  simp only [gridCut,gridOp_conv,convGrid]
  fun_prop

namespace Ensemble
variable (S : Ensemble) {q : ℕ}

theorem noise_continuous (q n : ℕ) : Continuous (S.W q n) :=
  (continuous_pi fun x => (hermite_continuous (S.C n) q).comp (continuous_apply x)).comp
    (noise_cont _ _)

theorem noise_lp (H : Cutoff ρ) (hs : 0 < s) (hq : q ≤ 3) (hr : 1 ≤ r) :
    ∃ C, 0 < C ∧ ∀ᶠ n in atTop,
      lpNorm (fun w => gn ρ (-s) (S.W q n w)) (ENNReal.ofReal r) (S.P n) ≤ C := by
  apply Moments.lp (S.noise_mom H hs hq) (zero_lt_one.trans_le hr)
  filter_upwards [S.laws] with n h
  exact h.allLp ((gn_cont _ _ _).comp (S.noise_continuous q n))

theorem auxwick (H : Cutoff ρ) (hs : 0 < s) (hq : q ≤ 3) (hr : 1 ≤ r) :
    Tendsto (fun i => lpNorm (fun w => gn ρ (-s) (S.W q i.2 w - S.cutW ρ q i w))
      (ENNReal.ofReal r) (S.joint i)) iter (𝓝 0) := by
  apply Fading.lp (S.noise_error (Ψ := fun _ => ρ) (fun _ => H) H hs hq) (zero_lt_one.trans_le hr)
  filter_upwards [iter_snd.eventually S.laws] with i h
  exact h.allLp ((gn_cont _ _ _).comp ((S.noise_continuous q _).sub
    ((grid_cut_continuous ρ _ _ _ _).comp (noise_cont _ _))))

end Ensemble
end Kawasaki.Auxiliary
