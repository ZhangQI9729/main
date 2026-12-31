import Kawasaki.NoiseSpeed

/-! A union bound over all sites at one deterministic time. -/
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

theorem exp_grid (z : Grid N → ℝ) :
    exp ‖z‖ ≤ ∑ x, (exp (z x)+exp (-z x)) := by
  obtain ⟨x,hx,he⟩ := exists_max_image univ (fun x => ‖z x‖) univ_nonempty
  have hh : ‖z‖ ≤ ‖z x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => he i (mem_univ i)
  apply (exp_le_exp.mpr hh).trans
  apply le_trans _ (single_le_sum (f := fun j => exp (z j)+exp (-z j))
    (fun j _ => by positivity) hx)
  rw [Real.norm_eq_abs,abs_eq_max_neg,max_def]
  split
  · exact le_add_of_nonneg_left (Real.exp_pos _).le
  exact le_add_of_nonneg_right (Real.exp_pos _).le

def spatialCost (N : ℕ) (V : ℝ) :=
  Fintype.card (Grid N)*(2*exp (mgfCost*V+1))

theorem spatial_pos (N : ℕ) (V : ℝ) : 0 < spatialCost N V := by unfold spatialCost; positivity

theorem Steady.spatial (h : Steady K β θ Q δ m P)
    (hm' : |(m:ℝ)/Fintype.card (Grid N)| ≤ 1/2) (hβ : |β| ≤ 2)
    (hd : 0 < δ) (hq : Q = Fintype.card (Grid N)*δ^2)
    (hk : K.TranslationInvariant) (ha : Stable K Q θ)
    (hl : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)
    (hv : ∑ i ∈ freqBox N, K.auxVariance Q θ i ≤ V) :
    (∫ w, exp ‖noise K δ w‖ ∂P) ≤ spatialCost N V := by
  let F (x : Grid N) (w : State N) := exp (noise K δ w x) + exp (-noise K δ w x)
  have hi (x : Grid N) : Continuous (fun w => noise K δ w x) :=
    (continuous_apply x).comp (noise_cont K δ)
  have hF (x : Grid N) : Integrable (F x) P :=
    h.int ((continuous_exp.comp (hi x)).add (continuous_exp.comp (hi x).neg))
  apply (integral_mono (h.int (continuous_exp.comp (noise_cont K δ).norm))
    (integrable_finset_sum _ (fun x _ => hF x)) (fun w => exp_grid (noise K δ w))).trans
  rw [integral_finset_sum _ (fun x _ => hF x)]
  apply le_trans (b := ∑ _x : Grid N, 2*exp (mgfCost*V+1))
  · apply sum_le_sum
    intro x _
    have hb := h.site_laplace hm' hβ hd hq hk ha hl x
    have hh := exp_le_exp.mpr (add_le_add_left
      (mul_le_mul_of_nonneg_left hv mgfCost_pos.le) 1)
    unfold F
    erw [integral_add (h.int (continuous_exp.comp (hi x))) (h.int (continuous_exp.comp (hi x).neg)),
      two_mul]
    simpa only [_root_.one_mul,neg_one_mul] using
      add_le_add ((hb 1 (by norm_num)).trans hh) ((hb (-1) (by norm_num)).trans hh)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_rfl

end Kawasaki.Auxiliary
