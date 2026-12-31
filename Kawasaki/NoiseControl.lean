import Kawasaki.SampledEnsemble

/-! l:noise. Critical Wick controls and removal of the smooth cutoff
in the prescribed order, in every finite moment. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh Chaos
namespace Ensemble
variable (S : Ensemble) {ρ : Plane → ℝ} {s t : ℝ} {q p j J n : ℕ}

theorem large_order (hs : 0 < s) (j : ℕ) :
    ∃ p : ℕ, j ≤ 2*p ∧ 0 < p ∧ 4 < s*(2*p:ℕ) := by
  obtain ⟨p,hp₁,hp₂⟩ := (tendsto_natCast_atTop_atTop.eventually
    ((eventually_gt_atTop (j:ℝ)).and (eventually_gt_atTop (4/s)))).exists
  have hj : j < p := by exact_mod_cast hp₁
  refine ⟨p,by omega,by omega,?_⟩
  push_cast
  linarith [(div_lt_iff₀ hs).mp hp₂]

theorem wick_ext (H : Cutoff ρ) (hs : 0 < s) (hq : q ≤ 3) (hq' : 0 < q) :
    Moments atTop S.P (fun n w => ‖extendField H (-s) (S.W q n w)‖) := by
  obtain ⟨L,_,hL⟩ := H.sampling
  apply Moments.of_large
  intro j
  obtain ⟨p,hj,hp,ht⟩ := large_order hs j
  have hu := besovCost_pos ht L
  have hv := scalarTail_nonneg S.pos q hp 0
  refine ⟨2*p,hj,besovCost s p L * (scalarTail S.B q p 0 + 1),by positivity,?_⟩
  filter_upwards [S.scales,S.laws,(gridLoss_limit S.hn H S.B S.c S.D S.r S.d q p).eventually
    (ge_mem_nhds zero_lt_one)] with n a h he
  simp only [abs_norm]
  have hc : Continuous (S.W q n) :=
    (continuous_pi fun x => (a.wick_price H hq x).continuous).comp (noise_cont _ _)
  exact Upper.of_integral (h.int (((ext_cont H (-s) _).comp hc).norm.pow _))
    ((Rough.wick_bound a h H hL hp ht hq hq').trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hu.le))

def diffZ (ρ : Plane → ℝ) (q : ℕ) (i : ℕ × ℕ) (w : State (S.size i.2)) :=
  noiseError (S.K i.2) (S.Q i.2) (S.C i.2) ρ q i.1 (S.Z i.2 w)

/-- The error may use a different mask at each radius. The sampling constant
and the scalar tail are common. The grid loss vanishes at each fixed radius. -/
theorem wick_diff_ext {Ψ : ℕ → Plane → ℝ} (G : ∀ j, Cutoff (Ψ j)) (hs : 0 < s) (hq : q ≤ 3) :
    Fading iter S.joint (fun i w => ‖extendField (G i.1) (-s) (S.diffZ (Ψ i.1) q i w)‖) := by
  obtain ⟨L,_,hL⟩ := (G 0).sampling
  apply Fading.of_large
  intro j
  obtain ⟨p,hj,hp,ht⟩ := large_order hs j
  refine ⟨2*p,hj,fun ε hε => ?_⟩
  have hu := besovCost_pos ht L
  have hl := (scalarTail_limit S.B q hp).const_mul (besovCost s p L)
  rw [mul_zero] at hl
  obtain ⟨l,hl'⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  rw [show iter = atTop.curry atTop from rfl,eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (2^l)] with J hJ hj'
  have hv := ((gridLoss_limit S.hn (G J) S.B S.c S.D S.r S.d q p).const_add
    (scalarTail S.B q p l)).const_mul (besovCost s p L)
  rw [add_zero] at hv
  filter_upwards [S.scales,S.laws,hv.eventually (ge_mem_nhds hl')] with n a h he
  simp only [abs_norm]
  have hc : Continuous (S.diffZ (Ψ J) q (J,n)) :=
    (continuous_pi fun x => ((a.wick_price (G J) hq x).continuous).sub
      (a.cut_price (G J) hq (zero_lt_one.trans hJ) x).continuous).comp (noise_cont _ _)
  exact Upper.of_integral (h.int (((ext_cont (G J) (-s) _).comp hc).norm.pow _))
    ((Rough.noise_approx a h (G J) hL hp ht hq hJ hj').trans he)

end Ensemble
end Kawasaki.Auxiliary
