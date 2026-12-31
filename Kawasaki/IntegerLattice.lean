import Kawasaki.RadiusArray
import Kawasaki.LatticeMoments

/-! The integer error in l:mom, expressed by applying the projected power to the actual extended spin field. -/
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
open Wick
variable {s p D : ℝ} {j : ℕ} {q : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {Φ : ProbabilityMeasure Spectrum} {W : Type} [MeasurableSpace W]
    {P : Measure W} [IsProbabilityMeasure P] {Y : FieldVersions H W}
    {U V : WickMap H}

def latticePower (H : Cutoff ρ) (K : ∀ n, Kac (Grid (size n))) (s d b : ℝ) (j : ℕ)
    (n : ℕ) (σ : Config (Grid (size n))) :=
  extendField H (-s) ((K n).gridWick d b ((K n).counterterm d b) j σ)

theorem LatticeMoments.first_moments (h : LatticeMoments H K q D d b) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ n, (∫ σ, ‖observedField H (-1) K d b n σ‖^k ∂(q n).toMeasure) ≤ C := by
  obtain ⟨C,_,he⟩ := (h 1 zero_lt_one k (by exact_mod_cast hk)).1
  exact ⟨C,fun n => by simpa only [observedField,Real.rpow_natCast] using he n⟩

theorem LatticeMoments.integer_cut (h : LatticeMoments H K q D d b)
    (hn : Tendsto size atTop atTop) (hb : b = 1/2) (hs : 0 < s) (hp : 1 ≤ p) (hj : j ≤ 3) :
    Tendsto (fun i => limsup (fun n =>
      eLpNorm (latticePower H K s d b j n - wickField H (-1) (-s) D j i ∘
        observedField H (-1) K d b n) (ENNReal.ofReal p) (q n).toMeasure)
        atTop) atTop (𝓝 0) := by
  apply ((h s hs p hp).2 hb j hj).2.congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  apply limsup_congr
  filter_upwards [hn.eventually (eventually_ge_atTop (2*j*i))] with n hN
  apply congrArg (fun f => eLpNorm f (ENNReal.ofReal p) (q n).toMeasure)
  funext σ
  simp only [latticePower,Pi.sub_apply,Function.comp_apply,observedField,Kac.wickError,
    extendField_sub,wickField_grid H (-1) (-s) D j i hi hN]

end Kawasaki

