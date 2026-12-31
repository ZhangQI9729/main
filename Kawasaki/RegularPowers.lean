import Kawasaki.StencilMomentPower

/-! e:sobpowers. Only one moment of each higher even dissipation
appears on the right of the averaged block estimate. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
variable {u v b L : ℝ}

theorem gain_power (hp : 0 < p) (j : ℕ) :
    dyadicWeight (gain p) j ^ p = dyadicWeight (1/2) j := by
  rw [weight_power,gain]
  push_cast
  rw [show (2*(p:ℝ))⁻¹*p = 1/2 by field_simp]

namespace Ensemble
variable (S : Ensemble)

theorem spatial_moment (H : Cutoff ρ) (q : ℕ) :
    ∃ A, 0 < A ∧ ∀ᶠ n in atTop, Upper (S.P n) (fun w => momentGrid (S.Y n w) q) A := by
  have hp : Even (2*q+2) := even_iff_two_dvd.mpr ⟨q+1,by omega⟩
  obtain ⟨A,hA,ha⟩ := S.energy_bound H hp (by omega)
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,S.scales] with n h a
  apply h.mono _ le_rfl
  refine ae_of_all _ fun w => ?_
  apply (moment_lower _ (by omega : q ≤ (2*q+2)+2)).trans
  unfold total
  linarith [diss_nonneg (S.K n) a.hQ hp (by omega) (S.Y n w)]

theorem power_blocks (H : Cutoff ρ) (hp : 0 < p) (q : ℕ) :
    S.BandOrder ρ (gain p) p (fun n w => S.Y n w ^ q) := by
  have he : Even (4*p) := even_iff_two_dvd.mpr ⟨2*p,by omega⟩
  obtain ⟨L,hL,hl⟩ := S.shifts he (by omega)
  obtain ⟨A,hA,ha⟩ := H.block_moment (le_refl (0:ℝ))
  obtain ⟨B,hB,hb⟩ := H.block_moment (by norm_num : (0:ℝ) ≤ 1/2)
  obtain ⟨U,hU,hu⟩ := S.energy_bound H he (by omega)
  obtain ⟨V,hV,hv⟩ := S.spatial_moment H ((q-1)*(4*p))
  obtain ⟨W,hW,hw⟩ := S.spatial_moment H (q*(2*p))
  let M := (q:ℝ)^(2*p)
  have hM : 0 ≤ M := by unfold M; positivity
  let T := A^(2*p-1)
  have hT : 0 < T := pow_pos hA _
  refine ⟨T*A*W + T*B*(M*(L*U+2*V)),by positivity,?_⟩
  filter_upwards [S.scales,hl,hu,hv,hw,S.hn.eventually (eventually_ge_atTop 16)] with
    n a hs h1 h2 h3 hn
  intro j hj
  have hx := (ha _ hn).2 j hj
  simp only [dyadicWeight,rpow_zero,one_pow,one_mul] at hx
  by_cases hz : j = 0
  · subst j
    apply ((h3.scale (show 0 ≤ T*A by positivity)).increase
      (le_add_of_nonneg_right (by positivity : 0 ≤ T*B*(M*(L*U+2*V))))).mono _ le_rfl
    refine ae_of_all _ fun w => ?_
    rw [dyadicWeight,pow_zero,one_mul]
    apply (stencil_basic hp hx (S.Y n w^q)).trans_eq
    simp only [T,momentGrid,Pi.pow_apply,abs_pow,pow_mul]
  have hg := (hb _ hn).2 j hj
  have ht := (((h1.scale hL.le).add (h2.scale (by norm_num : (0:ℝ) ≤ 2))).scale hM).scale
    (by positivity : 0 ≤ T*B)
  apply ht.mono _ (le_add_of_nonneg_left (by positivity))
  refine ae_of_all _ fun w => ?_
  let X := M * (L*total (S.K n) (S.Q n) (4*p) (S.Y n w) +
    2*momentGrid (S.Y n w) ((q-1)*(4*p)))
  have hX : 0 ≤ X := by
    have := total_one (S.K n) a.hQ he (by omega) (S.Y n w)
    have := moment_nonneg (S.Y n w) ((q-1)*(4*p))
    unfold X; positivity
  have hdiff (v) : momentGrid (deltaGrid v (S.Y n w^q)) (2*p) ≤ ‖gridPoint v‖^(1/2:ℝ) * X :=
    (hs.power_diff a.hQ hL hp _ _ q).trans_eq (by unfold X M; ring)
  rw [mul_pow,gain_power hp]
  apply (mul_le_mul_of_nonneg_left (stencil_diff hp hx (H.grid_zero _ (by omega : 1 ≤ j))
    hdiff) (Kawasaki.weight_pos _ _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hT.le) hX)
  unfold T; exact le_of_eq (by ring)

theorem power_sob (H : Cutoff ρ) (hp : 0 < p) (q : ℕ) (ht : 2*s < gain p) :
    S.AtOrder p (fun n w => gridHSq s (cx (S.Y n w ^ q))) :=
  (S.power_blocks H hp q).sob H hp ht

end Ensemble
end Kawasaki.Auxiliary
