import Kawasaki.CovarianceSlope

/-! A compact maximum argument for the row equation. Only a small
one-sided Euler step needs to preserve the set of test rows. -/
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

def RowDomain (K : Kac (Grid N)) (Q θ : ℝ) (S : Set (Grid N → ℝ)) :=
  IsCompact S ∧ (∀ u ∈ S, ∑ x, u x = 0) ∧
  ∀ u ∈ S, ∀ᶠ t in 𝓝[>] (0:ℝ), direction u (relax K Q θ u) t ∈ S

theorem RowDomain.maximum {S : Set (Grid N → ℝ)} (h : RowDomain K Q θ S)
    {F : (Grid N → ℝ) → ℝ} (hf : Continuous F)
    (hd : ∀ u ∈ S, u ≠ 0 → ∃ d > 0, HasDerivAt (fun t => F (direction u (relax K Q θ u) t)) d 0)
    (hu : u ∈ S) : F u ≤ F 0 := by
  obtain ⟨v,hv,hmax⟩ := h.1.exists_isMaxOn ⟨u,hu⟩ hf.continuousOn
  suffices v = 0 from (hmax hu).trans_eq (congrArg F this)
  by_contra hn
  obtain ⟨d,hd,he⟩ := hd v hv hn
  have he' := hasDerivWithinAt_iff_tendsto_slope.mp (he.hasDerivWithinAt (s := Set.Ici 0))
  rw [Set.Ici_diff_left] at he'
  apply hd.not_ge
  apply le_of_tendsto he'
  filter_upwards [h.2.2 v hv,self_mem_nhdsWithin] with t ht hp
  rw [slope_def_field,direction_zero,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax ht)) (Set.mem_Ioi.mp hp).le

@[fun_prop] theorem intensity_cont (i : Grid N) :
    Continuous (fun u : Grid N → ℝ => intensity u i) := by
  unfold Chaos.intensity Chaos.symbol
  fun_prop

@[fun_prop] theorem energy_cont (N : ℕ) : Continuous (energy (N := N)) := by
  unfold energy
  exact continuous_finset_sum _ fun _ _ => intensity_cont _

@[fun_prop] theorem covariance_cont (K : Kac (Grid N)) (Q θ : ℝ) :
    Continuous (covariance K Q θ) := by
  unfold covariance
  exact continuous_finset_sum _ fun _ _ => (intensity_cont _).mul continuous_const

def bandBox (N : ℕ) : Set (Grid N → ℝ) :=
  {u | (∑ x, u x) = 0 ∧ ∀ i ∈ freqBox N, intensity u (index N i) ≤ 1}

theorem band_energy (hu : u ∈ bandBox N) : energy u ≤ Fintype.card (Grid N) := by
  apply (sum_le_sum hu.2).trans_eq
  rw [← sum_index N (fun _ => (1:ℝ)),sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem band_compact (N : ℕ) : IsCompact (bandBox N) := by
  have hc : IsClosed (bandBox N) := by
    unfold bandBox
    rw [Set.setOf_and]
    refine (isClosed_eq (continuous_finset_sum _ fun x _ => continuous_apply x)
      continuous_const).inter ?_
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (intensity_cont _) continuous_const
  refine (isCompact_closedBall (0 : Grid N → ℝ) 1).of_isClosed_subset hc fun u hu => ?_
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  have he := band_energy hu
  rw [energy_eq,mul_le_iff_le_one_right (by positivity)] at he
  have hu' := (single_le_sum (s := univ) (f := fun x => u x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ x)).trans he
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (u x)]

end Kawasaki.Auxiliary
