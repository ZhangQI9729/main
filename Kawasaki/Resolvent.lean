import Kawasaki.Form
import Kawasaki.SwapPath
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.QuadraticDiscriminant

/-! §5, e:dual and e:resolventnorm. Invert on the full space by a maximum principle,
then take the dual with the possibly degenerate sector weight. -/
open Finset Real
noncomputable section
namespace Kawasaki.Kac
variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
  (k : Kac I) (β : ℝ) (m : ℤ) (e : B → I × I) (α : ℝ)

def pair (F g : Config I → ℝ) := ∑ σ, k.gibbs β m σ * F σ * g σ

theorem pair_symm (F g : Config I → ℝ) : k.pair β m F g = k.pair β m g F :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem pair_sq (F : Config I → ℝ) :
    k.pair β m F F = ∑ σ, k.gibbs β m σ * F σ ^ 2 := by
  simp only [pair, sq, mul_assoc]

theorem pair_nonneg (F : Config I → ℝ) : 0 ≤ k.pair β m F F := by
  rw [pair_sq]
  exact sum_nonneg fun _ _ => mul_nonneg (k.gibbs_nonneg _ _ _) (sq_nonneg _)

theorem pair_cauchy (F g : Config I → ℝ) :
    |k.pair β m F g| ≤ √(k.pair β m F F) * √(k.pair β m g g) := by
  rw [pair_sq, pair_sq]
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa only [abs_mul, abs_of_nonneg (k.gibbs_nonneg β m _), sq_abs] using
      weighted_cauchy (k.gibbs β m) (fun σ => |F σ|) (fun σ => |g σ|) (k.gibbs_nonneg β m))

def shift : (Config I → ℝ) →ₗ[ℝ] (Config I → ℝ) where
  toFun g σ := g σ - k.generator β e α g σ
  map_add' f g := by
    ext σ
    simp only [Pi.add_apply, generator]
    simp_rw [add_sub_add_comm (f _) (g _) (f _) (g _), mul_add, sum_add_distrib,
      add_div, add_sub_add_comm]
  map_smul' a g := by
    ext σ
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, generator]
    simp_rw [← mul_sub, mul_left_comm (k.rate _ _ _ _) a, ← mul_sum, mul_div_assoc]
    ring

theorem shift_apply (g : Config I → ℝ) (σ : Config I) :
    k.shift β e α g σ = g σ - k.generator β e α g σ := rfl

theorem shift_maximum (hα : 0 < α) {g : Config I → ℝ} (hg : k.shift β e α g = 0)
    (σ : Config I) : g σ ≤ 0 := by
  obtain ⟨τ,_,ht⟩ := exists_max_image (univ : Finset (Config I)) g univ_nonempty
  have hL : k.generator β e α g τ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun _ _ =>
      mul_nonpos_of_nonneg_of_nonpos (k.rate_pos _ _ _ _).le
        (sub_nonpos.mpr (ht _ (mem_univ _)))) hα.le
  have he : g τ - k.generator β e α g τ = 0 := congrFun hg τ
  exact (ht σ (mem_univ _)).trans ((sub_eq_zero.mp he).le.trans hL)

theorem shift_injective (hα : 0 < α) : Function.Injective (k.shift β e α) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro g hg
  have hn : k.shift β e α (-g) = 0 := by rw [map_neg, hg, neg_zero]
  ext σ
  exact le_antisymm (k.shift_maximum β e α hα hg σ)
    (neg_nonpos.mp (k.shift_maximum β e α hα hn σ))

def resolvent (hα : 0 < α) : (Config I → ℝ) ≃ₗ[ℝ] (Config I → ℝ) :=
  (LinearEquiv.ofBijective (k.shift β e α)
    ⟨k.shift_injective β e α hα, LinearMap.injective_iff_surjective.mp
      (k.shift_injective β e α hα)⟩).symm

@[simp] theorem shift_resolvent (hα : 0 < α) (F : Config I → ℝ) :
    k.shift β e α (k.resolvent β e α hα F) = F :=
  (k.resolvent β e α hα).symm_apply_apply F

theorem shift_symm (f g : Config I → ℝ) :
    k.pair β m f (k.shift β e α g) = k.pair β m g (k.shift β e α f) := by
  simp only [pair, shift_apply, mul_sub, sum_sub_distrib]
  rw [k.reversible β m e α f g]
  exact congrArg (fun s => s - _) (k.pair_symm β m f g)

theorem shift_diagonal (g : Config I → ℝ) :
    k.pair β m g (k.shift β e α g) = k.pair β m g g + k.form β m e α g := by
  simp only [pair, form, shift_apply, mul_sub, sum_sub_distrib]
  rw [sub_eq_add_neg]

theorem shift_nonneg (hα : 0 < α) (g : Config I → ℝ) :
    0 ≤ k.pair β m g (k.shift β e α g) := by
  rw [shift_diagonal]
  exact add_nonneg (k.pair_nonneg _ _ _) (k.form_nonneg _ _ _ _ hα.le _)

theorem shift_cauchy (hα : 0 < α) (f g : Config I → ℝ) :
    (k.pair β m f (k.shift β e α g)) ^ 2 ≤
      k.pair β m f (k.shift β e α f) * k.pair β m g (k.shift β e α g) := by
  have h (t : ℝ) :
      0 ≤ k.pair β m f (k.shift β e α f) * (t * t) +
      (2 * k.pair β m f (k.shift β e α g)) * t + k.pair β m g (k.shift β e α g) := by
    apply (k.shift_nonneg β m e α hα (t • f + g)).trans
    rw [map_add, map_smul, two_mul]
    conv_rhs => rw [add_mul]; lhs; rhs; rhs; rw [k.shift_symm β m e α f g]
    simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    simp only [← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

/-- The set whose supremum defines the dual norm in e:dual. -/
def tests (F : Config I → ℝ) : Set ℝ :=
  {r | ∃ g, k.pair β m g g + k.form β m e α g ≤ 1 ∧ r = |k.pair β m F g|}

def resNorm (F : Config I → ℝ) := sSup (k.tests β m e α F)

theorem zero_test (F : Config I → ℝ) : 0 ∈ k.tests β m e α F := by
  refine ⟨0, ?_, ?_⟩ <;> simp [pair, form]

theorem res_max (hα : 0 < α) (F : Config I → ℝ) :
    IsGreatest (k.tests β m e α F) √(k.pair β m F (k.resolvent β e α hα F)) := by
  let u := k.resolvent β e α hα F
  have hu : k.shift β e α u = F := k.shift_resolvent β e α hα F
  have hQ : k.pair β m u (k.shift β e α u) = k.pair β m F u := by
    rw [hu, pair_symm]
  have h0 := k.shift_nonneg β m e α hα u
  rw [hQ] at h0
  constructor
  · change √(k.pair β m F u) ∈ _
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.sqrt_zero]; exact k.zero_test _ _ _ _ _
    let s := √(k.pair β m F u)
    have hs : 0 < s := sqrt_pos.mpr h
    have hs2 : s ^ 2 = k.pair β m F u := sq_sqrt h.le
    refine ⟨s⁻¹ • u, ?_, ?_⟩
    · rw [← shift_diagonal, map_smul]
      have hscale : k.pair β m (s⁻¹ • u) (s⁻¹ • k.shift β e α u) =
          s⁻¹ ^ 2 * k.pair β m u (k.shift β e α u) := by
        simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [hscale, hQ, ← hs2, inv_pow, inv_mul_cancel₀ (by positivity)]
    · have hscale : k.pair β m F (s⁻¹ • u) = s⁻¹ * k.pair β m F u := by
        simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      change s = _
      rw [hscale, ← hs2, sq, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, abs_of_pos hs]
  · rintro _ ⟨g,hg,rfl⟩
    rw [← shift_diagonal] at hg
    have h := k.shift_cauchy β m e α hα g u
    rw [hQ, hu, k.pair_symm β m g F] at h
    exact (Real.le_sqrt (abs_nonneg _) h0).mpr (by
      rw [sq_abs]
      exact h.trans (mul_le_of_le_one_left h0 hg))

theorem resNorm_eq (hα : 0 < α) (F : Config I → ℝ) :
    k.resNorm β m e α F = √(k.pair β m F (k.resolvent β e α hα F)) :=
  (k.res_max β m e α hα F).csSup_eq

theorem resNorm_nonneg (hα : 0 < α) (F : Config I → ℝ) :
    0 ≤ k.resNorm β m e α F := by
  rw [k.resNorm_eq β m e α hα]
  exact sqrt_nonneg _

theorem resNorm_sq (hα : 0 < α) (F : Config I → ℝ) :
    k.resNorm β m e α F ^ 2 = k.pair β m F (k.resolvent β e α hα F) := by
  rw [k.resNorm_eq β m e α hα]
  apply sq_sqrt
  have h := k.shift_nonneg β m e α hα (k.resolvent β e α hα F)
  rwa [shift_resolvent, pair_symm] at h

theorem resolvent_energy (hα : 0 < α) (F : Config I → ℝ) :
    let u := k.resolvent β e α hα F
    k.pair β m u u + k.form β m e α u = k.resNorm β m e α F ^ 2 := by
  dsimp only
  rw [← shift_diagonal, shift_resolvent, k.resNorm_sq β m e α hα, pair_symm]

theorem resNorm_le (hα : 0 < α) (F : Config I → ℝ) {C : ℝ}
    (h : ∀ g, k.pair β m g g + k.form β m e α g ≤ 1 → |k.pair β m F g| ≤ C) :
    k.resNorm β m e α F ≤ C := by
  obtain ⟨g,hg,he⟩ := (k.res_max β m e α hα F).1
  rw [k.resNorm_eq β m e α hα, he]
  exact h g hg

theorem resNorm_test (hα : 0 < α) (F g : Config I → ℝ)
    (hg : k.pair β m g g + k.form β m e α g ≤ 1) :
    |k.pair β m F g| ≤ k.resNorm β m e α F := by
  rw [k.resNorm_eq β m e α hα]
  exact (k.res_max β m e α hα F).2 ⟨g,hg,rfl⟩

theorem resNorm_le_L2 (hα : 0 < α) (F : Config I → ℝ) :
    k.resNorm β m e α F ≤ √(k.pair β m F F) := by
  apply k.resNorm_le β m e α hα
  intro g hg
  exact (k.pair_cauchy β m F g).trans (mul_le_of_le_one_right (sqrt_nonneg _)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [k.form_nonneg β m e α hα.le g]⟩))

end Kawasaki.Kac

