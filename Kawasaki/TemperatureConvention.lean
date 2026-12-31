import Kawasaki.DynamicalLimit

/-! The counterterm convention at fixed microscopic temperature and the scale of its correction. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}

theorem counterterm_shift {ε : ℝ} (hε : 0 < ε) (ha : 0 < a) (d A C c : ℝ) :
    criticalBeta ε (accel a (1/2) ε) (amplitude d (1/2) ε) (C+c)
        (A-3*(d^2/(6*a))*c) =
      criticalBeta ε (accel a (1/2) ε) (amplitude d (1/2) ε) C A := by
  rw [critical_beta_power hε,critical_beta_power hε]
  field_simp
  ring

theorem TemperatureRegime.scale_bound
    (ht : TemperatureRegime size K β a d b ν A)
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n)| ≤
        C*(1+|Real.log (mesh (size n))|) := by
  rcases ht with ⟨rfl,hβ⟩|⟨_,_,_,hβ⟩
  · obtain ⟨L,hL,hl⟩ := h.kaclog hf hn hg hd (by norm_num : (0:ℝ) < 1/2) (by norm_num) hk
    refine ⟨|A|+3*(d^2/(6*a))*L,by positivity,?_⟩
    filter_upwards [hl,hβ] with n hc he
    rw [he,critical_identity (mesh_pos _).ne' (accel_positive ha _ _).ne',
      cubic_critical (mesh_pos _),add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by positivity : 0 < 3*(d^2/(6*a))),mul_assoc _ L]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))
      (mul_le_mul_of_nonneg_left hc (by positivity))
  have hl := (hβ.tendsto_div_nhds_zero.div_const 2).const_add A
  rw [zero_div,add_zero] at hl
  refine ⟨|A|+1,by positivity,?_⟩
  filter_upwards [hl.abs.eventually (ge_mem_nhds (lt_add_one _))] with n he
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _)))
  apply le_trans _ he
  apply le_of_eq
  congr 1
  dsimp only [tempScale]
  have := accel_positive ha b (size n)
  have := mesh_pos (size n)
  field_simp
  ring

end Kawasaki

