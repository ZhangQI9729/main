import Kawasaki.CriticalMom

/-! The critical relaxation contracts the sum of absolute values of
a real row. Its square is bounded by the unweighted spectral energy. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}

def mass (u : Grid N → ℝ) := ∑ x, |u x|

def ball (N : ℕ) : Set (Grid N → ℝ) :=
  {u | (∑ x, u x) = 0 ∧ mass u ≤ 1}

theorem mass_pos (u : Grid N → ℝ) : 0 ≤ mass u := sum_nonneg fun _ _ => abs_nonneg _

theorem mass_sq (u : Grid N → ℝ) : mass u ^ 2 ≤ energy u := by
  rw [energy_eq]
  simpa only [mass,card_univ,sq_abs] using
    sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |u i|)

theorem mass_eval (u y : Grid N → ℝ) : |evaluate u y| ≤ mass u * ‖y‖ := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mass,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,← Real.norm_eq_abs (y i)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (abs_nonneg _)

theorem ball_band (hu : u ∈ ball N) : u ∈ bandBox N := by
  refine ⟨hu.1,fun i _ => pow_le_one₀ (norm_nonneg _) ?_⟩
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,mode_norm,Complex.norm_real,Real.norm_eq_abs,mul_one]
  exact hu.2

theorem apply_mass (K : Kac (Grid N)) (u : Grid N → ℝ) : mass (K.apply u) ≤ mass u := by
  apply le_trans _ (apply_total K (fun x => |u x|)).le
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (K.nonneg i x)]

theorem lin_mass (K : Kac (Grid N)) (u : Grid N → ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mass (lin K 1 t u) ≤ mass u := by
  have he : mass (lin K 1 t u) ≤ (1-t)*mass u + t*mass (K.apply u) := by
    rw [mass,mass,mass,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold Refresh.lin
    rw [mul_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
  linarith [mul_le_mul_of_nonneg_left (apply_mass K u) ht]

theorem ball_domain (K : Kac (Grid N)) (hQ : 0 < Q) :
    RowDomain K Q 1 (ball N) := by
  refine ⟨?_,fun _ hu => hu.1,fun u hu => ?_⟩
  · apply (band_compact _).of_isClosed_subset _ (fun _ hu => ball_band hu)
    unfold ball
    rw [Set.setOf_and]
    exact (isClosed_eq (continuous_finset_sum _ fun x _ => continuous_apply x)
      continuous_const).inter (isClosed_le (continuous_finset_sum _
        (fun x _ => (continuous_apply x).abs)) continuous_const)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (one_div_pos.mpr hQ))] with t ht ht'
    rw [relax_step]
    exact ⟨lin_center hu.1 _ _ _,(lin_mass K u (mul_nonneg hQ.le (Set.mem_Ioi.mp ht).le)
      ((le_div_iff₀' hQ).mp ht')).trans hu.2⟩

theorem Scale.loading_bound (a : Scale K β θ Q δ m c B) (hu : u ∈ bandBox N) (x : Grid N) :
    |loading K δ u x| ≤ B*δ :=
  band_small a.hd hu (a.symbols.trans_eq (by rw [a.hq]; ring)) a.invariant x

theorem Scale.kernel (a : Scale K β θ Q δ m c B) (x y : Grid N) : K.K x y ≤ (B+1)*δ^2 := by
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  have h := a.loading_bound (site_band N y 1 (by simp)) x
  simp only [loading,Kac.apply,_root_.one_mul,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true,← sum_mul,K.mass,abs_div,abs_of_pos a.hd] at h
  have he : 1 / (Fintype.card (Grid N):ℝ) ≤ δ^2 := by
    rw [div_le_iff₀' hn,← a.hq]; exact a.large
  linarith [(abs_le.mp ((div_le_iff₀ a.hd).mp h)).2]

end Kawasaki.Auxiliary
