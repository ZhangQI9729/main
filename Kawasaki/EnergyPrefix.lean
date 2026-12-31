import Kawasaki.EnergyStability

/-! Causality and stability on every prefix with the same random constant. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
  {b c e : ℝ → Phase} {k j r : ℝ → ℝ}
variable {L : ℝ}

theorem Ready.prefix (h : Ready M D χ T φ x f) (hφ : StrictMono φ) (ht : t ≤ T) :
    Ready M D χ t φ x f := by
  refine ⟨h.cont,fun _ hs => h.mass _ (Icc_subset_Icc_right ht hs),
    h.cube.mono_measure (time_le ht),h.real.filter_mono (ae_mono (time_le ht)),?_,?_⟩
  · obtain ⟨B,hB⟩ := h.sq
    refine ⟨B,hB.mono fun n hn => ?_⟩
    have hi := time_int (((power_cont H (φ n) χ D).comp h.cont).pow 8) T
    exact (time_integral_le ht hi (ae_of_all _ fun _ => by dsimp; positivity)).trans hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.res
    (Eventually.of_forall fun _ => integral_nonneg fun _ => residual_nn _ _ _ _ _)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
  exact time_integral_le ht (residue_int hn h.cont h.cube _ _)
    (ae_of_all _ fun _ => residual_nn _ _ _ _ _)

theorem Anchor.prefix (h : Anchor C ν A χ M D T φ z v K) (ht : t ∈ Icc 0 T) :
    Anchor C ν A χ M D t φ z v K := by
  refine ⟨h.dual,h.hn,h.hc,ht.1,h.seq,h.ref.prefix h.seq ht.2,?_,h.start⟩
  filter_upwards [h.cap] with n hn
  exact (accum_le (time_int ((baseRate_cont H C ν A χ D (φ n)).comp h.ref.cont) T)
    (fun _ => add_nonneg zero_le_one (mul_nonneg (by norm_num)
      (growth_nn _ _ _ _ _ _ h.hn le_rfl))) ht.2).trans hn

theorem Driven.prefix (h : Driven ν A χ M D T φ z v x f b L) (hφ : StrictMono φ)
    (ht : t ≤ T) : Driven ν A χ M D t φ z v x f b L :=
  ⟨h.path.prefix hφ ht,fun i r hr => h.drive i r (Icc_subset_Icc_right ht hr),
    h.lp.mono_measure (time_le ht),h.start,
    (accum_le (action_int h.lp) (fun _ => sq_nonneg _) ht).trans h.cost⟩

theorem Anchor.prefix_bound (h : Anchor C ν A χ M D T φ z v K)
    (hx : Driven ν A χ M D T φ z v x f b L)
    (hy : Driven ν A χ M D T φ z v y g c L) (ht : t ∈ Icc 0 T) :
    ‖loc (x t)-loc (y t)‖^2 ≤ exp (pairCost C ν χ K L) *
      (‖loc (x 0)-loc (y 0)‖^2 + action t (b-c)) := by
  have hu := ((h.prefix ht).stability (hx.prefix h.seq ht.2)
    (hy.prefix h.seq ht.2)).bound t (right_mem_Icc.mpr ht.1)
  rwa [tilt_zero,one_mul,loc_sub] at hu

theorem Anchor.prefix_damped (h : Anchor C ν A χ M D T φ z v K)
    (hx : Driven ν A χ M D T φ z v x f b L)
    (hy : Driven ν A χ M D T φ z v y g c L) (ht : t ∈ Icc 0 T)
    (hk : Integrable k (timeLaw T)) (hp : ∀ s, 0 ≤ k s)
    (he : MemLp (offset k (b-c) x y) 2 (timeLaw T)) :
    tilt k t * ‖loc (x t)-loc (y t)‖^2 ≤ exp (pairCost C ν χ K L) *
      (‖loc (x 0)-loc (y 0)‖^2 + tilt k t * action t (offset k (b-c) x y)) := by
  have hu := ((h.prefix ht).compare (hx.prefix h.seq ht.2)
    (hy.prefix h.seq ht.2) (hk.mono_measure (time_le ht.2)) hp
    (he.mono_measure (time_le ht.2))).bound t (right_mem_Icc.mpr ht.1)
  rwa [result,loc_sub,loc_sub] at hu

end Kawasaki.Energy

