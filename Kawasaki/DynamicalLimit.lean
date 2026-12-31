import Kawasaki.CriticalMain

/-! The two regimes of thm:main. The first theorem is independent of
the realization of the equilibrium chains. The second also constructs
these chains. No moment, approximation, SPDE or Gibbs assumption enters. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem Asymptotics
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}


def coupling (a d b : ℝ) : ℝ := if b = 1/2 then d^2/(6*a) else 0

def TemperatureRegime (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ)
    (a d b ν A : ℝ) : Prop :=
  let ε n := mesh (size n)
  let α n := accel a b (ε n)
  (b = 1/2 ∧ ∀ᶠ n in atTop, β n = criticalBeta (ε n) (α n) (amplitude d b (ε n))
    ((K n).counterterm d b) A) ∨
  (1/2 < b ∧ b < 1 ∧ A < 4*Real.pi^2*ν ∧
    (fun n => β n - (1 + 2*A*α n/(ε n)^2)) =o[atTop] (fun n => α n/(ε n)^2))

theorem Equilibrium.dynamical_limit
    (hc : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hg : 0 < g)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A) :
    let ν := moment2 F / (4*a*g^2)
    let χ := coupling a d b
    ∃ Φ, Wick.Canonical M a d ν A χ Φ ∧ MainResult hc H d M ν A χ Φ := by
  rcases ht with ⟨rfl,hβ⟩|⟨hb,hb',hA,hβ⟩
  · simpa only [coupling,if_true] using critical_main hc h hf H hn hd hg hm hk hβ
  have hν := h.diffusion_positive hf hn ha hg hd (by linarith : 0 < b) hb' hk
  have ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A) := by
    have hl := (hβ.tendsto_div_nhds_zero.div_const 2).const_add A
    rw [zero_div,add_zero] at hl
    apply hl.congr'
    filter_upwards with n
    dsimp only [tempScale]
    have := accel_positive ha b (size n)
    have := mesh_pos (size n)
    field_simp
    ring
  simp only [coupling,if_neg hb.ne']
  exact ⟨_,Wick.gaussian_gibbs M ha hd hν hA,stable_main hc h hf H hn hd hg hb hb' hk hm ht hA⟩

theorem dynamical_limit
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A) :
    let ν := moment2 F / (4*a*g^2)
    let χ := coupling a d b
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (μ : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (μ n)) (X : ∀ n, ℝ → Ω n → Config (Grid (size n)))
      (hc : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)) (Φ : ProbabilityMeasure Spectrum),
      Wick.Canonical M a d ν A χ Φ ∧ Equilibrium.MainResult hc H d M ν A χ Φ := by
  choose Ω mΩ μ X hμ hc using
    fun n => equilibrium_exists (K n) (β n) (m n) ha b (hv n) (hp n)
  exact ⟨Ω,mΩ,μ,hμ,X,hc,Equilibrium.dynamical_limit hc h hf H hn hd hg hm hk ht⟩

end Kawasaki
