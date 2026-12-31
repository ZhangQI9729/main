import Kawasaki.EnergyLocalizedRun

/-! A stopped derivative bound with a deterministic constant independent of the radius and realization. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

theorem LinearReference.zero (hz : LinearReference ht H M ν w Z) (i : RealMode) :
    w i ⟨0,le_rfl,ht⟩ = 0 := by
  rw [← hz.weak]
  simp [weakNoise,timeLaw]

theorem initialDerivative_estimate (H : Cutoff ρ) (hd : Dual ρ C) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 < χ) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0)
    (hz : ∀ p, ProjectedShift ht ρ D M ν A χ n p Z
      (diskRun ht ρ D M ν A χ n p w - diskPath n Z))
    (s : Window T) (hu : ∀ j t, t ≤ s → ‖sharpPowers H D n Z j t‖ ≤ B)
    (hp : ‖p‖ ≤ L) (q : Phase) :
    ‖initialDerivative ht H hn D M ν A χ p q w s‖ ≤
      localizedCost C ν A χ M T (L+1) B * ‖q‖ := by
  have h := (ContinuousMap.evalCLM ℝ s).hasFDerivAt.comp_hasDerivAt 0
    (diskRun_initial ht H hn hν hc D M A p q hw)
  change ‖(ContinuousMap.evalCLM ℝ s) (initialDerivative ht H hn D M ν A χ p q w)‖ ≤ _
  rw [← h.deriv]
  apply norm_deriv_le_of_lip' (mul_nonneg (localizedCost_pos _ _ _ _ _ _ _ _).le (norm_nonneg _))
  have hi : Continuous (fun z : ℝ => ‖p+z • q‖) := by fun_prop
  have ha : ‖p+(0:ℝ) • q‖ < L+1 := by simpa using hp.trans_lt (lt_add_one L)
  filter_upwards [(hi.tendsto 0).eventually_lt_const ha] with z hz'
  have he := (hz (p+z • q)).local_lipschitz (hz p) H hd hn hν hc s hu hz'.le
    (hp.trans (le_add_of_nonneg_right zero_le_one))
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul] at he
  simp only [Function.comp_apply,ContinuousMap.evalCLM_apply,zero_smul,add_zero,sub_zero]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using he

theorem stopped_derivative (H : Cutoff ρ) (M A T L B : ℝ) (hν : 0 < ν) (hc : 0 < χ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {D n} {ht : 0 ≤ T} {Z : Trajectory T} {w : Noise T},
      ∀ hn : 0 < n, LinearReference ht H M ν w Z → ∀ s : Window T,
        (∀ j t, t ≤ s → ‖sharpPowers H D n Z j t‖ ≤ B) →
          ∀ p q, ‖p‖ ≤ L → ‖initialDerivative ht H hn D M ν A χ p q w s‖ ≤ K*‖q‖ := by
  obtain ⟨C,hd⟩ := dual_exists H
  refine ⟨_,localizedCost_pos C ν A χ M T (L+1) B,?_⟩
  intro D n ht Z w hn hz s hu p q hp
  exact initialDerivative_estimate H hd hn hν hc hz.zero
    (fun p => (hz.diskRun_solution hn hν hc D A p).shift hz hn) s hu hp q

end Kawasaki.Energy

