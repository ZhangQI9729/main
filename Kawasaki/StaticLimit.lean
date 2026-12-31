import Kawasaki.WeakApproximation

/-! The input e:prep1 and its consequences under an arbitrary
subsequential weak limit of the extended equilibrium fields. -/
open MeasureTheory Filter Finset
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {h : Cutoff ρ} {s a D d b : ℝ} {r : ℕ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {m : ℕ → ℤ} {β C : ℕ → ℝ}

theorem extendField_sub (h : Cutoff ρ) (a : ℝ) {N : ℕ} (f g : Grid N → ℝ) :
    extendField h a (f-g) = extendField h a f - extendField h a g := by
  apply coeff_injective h a
  rw [coeff_sub]
  funext k
  simp only [extendField_coeff,Pi.sub_apply,dft,rawFT,Complex.ofReal_sub,
    sub_mul,sum_sub_distrib,sub_div]
  split <;> simp

def StaticApproximation (h : Cutoff ρ) (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n)))
    (β : ℕ → ℝ) (m : ℕ → ℤ) (D d b : ℝ) (C : ℕ → ℝ) (r : ℕ) :=
  ∀ a : ℝ, 0 < a → ∀ p : ℝ, 1 ≤ p → ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop, ∀ᶠ n in atTop,
    ∑ σ, (K n).gibbs (β n) (m n) σ *
      ‖extendField h (-a) ((K n).wickError ρ D d b (C n) r J σ)‖ ^ p ≤ ε

theorem StaticApproximation.first (hw : StaticApproximation h size K β m D d b C r) :
    WickApproximation h size K β m D d b C r := by
  intro ε hε
  filter_upwards [hw 1 zero_lt_one 1 le_rfl _ (half_pos hε)] with J hJ
  filter_upwards [hJ] with n hn
  simp only [Real.rpow_one] at hn
  exact hn.trans_lt (half_lt_self hε)

def GridLimit (h : Cutoff ρ) (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n)))
    (β : ℕ → ℝ) (m : ℕ → ℤ) (d b s : ℝ) (μ : Measure (Little h s)) :=
  WeakArray (fun n => (K n).gibbs (β n) (m n))
    (fun n σ => extendField h s ((K n).gridX d b σ)) μ

namespace GridLimit
variable {μ : Measure (Little h s)} [IsFiniteMeasure μ]
    (hl : GridLimit h size K β m d b s μ)
include hl

theorem static_bound (hs : s < 0) (hx : extendedMoments h size K β m (fun n => (K n).gridX d b))
    (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ n in atTop, ∑ σ, (K n).gibbs (β n) (m n) σ *
        ‖extendField h s ((K n).gridX d b σ)‖^j ≤ C) ∧
      Integrable (fun v => ‖v‖^j) μ ∧ (∫ v, ‖v‖^j ∂μ) ≤ C := by
  obtain ⟨L,hL,he⟩ := hx (-s) (neg_pos.mpr hs) j
  rw [neg_neg] at he
  exact ⟨L,hL,he,WeakArray.moment hl (fun n => (K n).gibbs_nonneg _ _)
    (continuous_norm.pow j) (fun _ => by positivity) he⟩

theorem allLp (hs : s < 0) (hx : extendedMoments h size K β m (fun n => (K n).gridX d b)) :
    AllLp μ (fun x => x) := by
  apply AllLp.of_pow continuous_id.aestronglyMeasurable
  intro j
  obtain ⟨_,_,_,hi,_⟩ := hl.static_bound hs hx j
  exact hi

theorem wick_cauchy (hn : Tendsto size atTop atTop) (ha : 0 < a)
    (hw : StaticApproximation h size K β m D d b C r) :
    MomentCauchy μ (wickField h s (-a) D r) := by
  apply WeakArray.approx hl (fun n => (K n).gibbs_nonneg _ _) (wickField_cont _ _ _ _ _)
    (fun n σ => extendField h (-a) ((K n).gridWick d b (C n) r σ))
  intro p hp ε he
  filter_upwards [hw a ha p hp ε he,eventually_ge_atTop 1] with J hJ hj
  filter_upwards [hJ,hn.eventually (eventually_ge_atTop (2*r*J))] with n hn' hN
  simpa only [wickField_grid h s (-a) D r J hj hN,Kac.wickError,extendField_sub] using hn'

end GridLimit

end Kawasaki
