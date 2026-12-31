import Kawasaki.TemperatureConvention

/-! The bound on the microscopic temperature in the paragraph following e:gaussbeta. -/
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

theorem TemperatureRegime.deviation
    (ht : TemperatureRegime size K β a d b ν A)
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |β n - 1| ≤ C * physRange g b (mesh (size n))^2 * (1+|Real.log (mesh (size n))|) := by
  obtain ⟨C,hC,hb⟩ := ht.scale_bound h hf hn ha hd hg hk
  refine ⟨2*a*g^2*C,by positivity,?_⟩
  filter_upwards [hb] with n hn
  have he := mesh_pos (size n)
  have hα := accel_positive ha b (size n)
  have hi : β n - 1 = 2*a*g^2 * physRange g b (mesh (size n))^2 *
      tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n) := by
    rw [tempScale,show (mesh (size n))^2*(β n-1)/(2*accel a b (mesh (size n))) =
      (mesh (size n))^2/(2*accel a b (mesh (size n))) * (β n-1) by ring]
    rw [← mul_assoc,mul_assoc (2*a*g^2),mul_comm (physRange _ _ _^2),range_balance he]
    field_simp
  rw [hi,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ 2*a*g^2 * physRange g b (mesh (size n))^2)]
  exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring)

end Kawasaki

