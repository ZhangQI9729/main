import Kawasaki.DynkinMoments
import Kawasaki.ModeModulus
import Kawasaki.IntegratedDrift

/-! Real trigonometric polynomials represented by the real part of
a finite complex exponential sum. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
open JumpSystem

structure Probe where
  support : Finset Frequency
  z : Spectrum

variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {ℓ : ∀ n, ((K n).gridHeat (β n) ha b).Schedule}
    {hx : ∀ n, Chain (ℓ n) (μ n) (X n)}

def observedField (H : Cutoff ρ) (s : ℝ) (K : ∀ n, Kac (Grid (size n))) (d b : ℝ) :=
  fun n σ => extendField H s ((K n).gridX d b σ)

def heatArray (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ) (ha : 0 < a) (b : ℝ) :=
  fun n => (K n).gridHeat (β n) ha b

namespace Probe
variable (p q : Probe)

def grid (K : ∀ n, Kac (Grid (size n))) (d b : ℝ) :=
  fun n => (K n).observable d b p.support p.z

def view (H : Cutoff ρ) (s : ℝ) (x : Little H s) :=
  polyPair p.support p.z (coeff H s x)

def energy (a d : ℝ) :=
  1/(a*d^2)*gradientPair p.support q.support p.z q.z

def cut (H : Cutoff ρ) (s D ν A χ : ℝ) (j : ℕ) (x : Little H s) :=
  cutoffDrift ρ D ν A χ p.support p.z j (coeff H s x)

theorem view_cont (H : Cutoff ρ) (s : ℝ) : Continuous (p.view H s) :=
  (polyPair_cont _ _).comp (continuous_pi (coeff_cont _ _))

theorem cut_cont (H : Cutoff ρ) (s D ν A χ : ℝ) (j) : Continuous (p.cut H s D ν A χ j) :=
  (cutoffDrift_cont _ _ _ _ _ _ _ _).comp (continuous_pi (coeff_cont _ _))

theorem grid_eq (hn : Tendsto size atTop atTop) (H : Cutoff ρ) (s d b : ℝ) :
    ∀ᶠ n in atTop, p.grid K d b n = p.view H s ∘ observedField H s K d b n := by
  filter_upwards [box_eventually hn p.support] with n hn'
  funext σ
  simp only [Function.comp_apply,view,observedField,extendField_fourier,polyPair_grid _ hn']
  rfl

theorem cut_eq (H : Cutoff ρ) (s D ν A χ : ℝ) (n j) :
    p.cut H s D ν A χ j ∘ observedField H s K d b n =
      (K n).cutTest ρ D d b ν A χ p.support p.z j :=
  funext fun σ => ((K n).cutTest_eq H s D d b ν A χ _ _ _ σ).symm

theorem rates (ha : 0 < a) (hd : 0 < d) (hb : b < 1) (hn : Tendsto size atTop atTop)
    (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant) (β : ℕ → ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ n in atTop, ∀ x,
      (heatArray K β ha b n).bracket (p.grid K d b n) (p.grid K d b n) x ≤ V ∧
      ∀ i, |p.grid K d b n ((heatArray K β ha b n).dest x i) - p.grid K d b n x| ≤ 1 := by
  obtain ⟨L,hL,he⟩ := test_bounds p.support p.z
  refine ⟨testVariance a d L,by unfold testVariance; positivity,?_⟩
  filter_upwards [hk,(testJump_limit hn hb d L).eventually (ge_mem_nhds zero_lt_one)]
    with n hn' hj x
  have hu := (K n).poly_bounds (β n) (mag x) ha hn' b p.support p.z (he _).1 hd x rfl
  exact ⟨hu.1, fun i => (hu.2 i).trans hj⟩

end Probe
end Kawasaki
