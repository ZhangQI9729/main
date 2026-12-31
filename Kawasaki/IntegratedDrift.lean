import Kawasaki.WickPairError
import Kawasaki.PeakL1

/-! §6, l:integrated-drift (i). The iterated filter first sends the grid
size to infinity at fixed cutoff and only then removes the cutoff. -/
open MeasureTheory Finset Real Filter
open scoped Topology
noncomputable section
namespace Kawasaki
open JumpSystem
variable {N : ℕ} {a : ℝ}

def Kac.cutoffResidual (K : Kac (Grid N)) (ρ : Plane → ℝ) (D d b ν A χ C : ℝ)
    (s : Finset Frequency) (z : Spectrum) (J : ℕ) :=
  K.limitingDrift (amplitude d b (mesh N)) C ν A χ s z - K.cutTest ρ D d b ν A χ s z J

def Kac.generatorError (K : Kac (Grid N)) (ρ : Plane → ℝ) (D β : ℝ) (ha : 0 < a)
    (d b ν A χ : ℝ) (s : Finset Frequency) (z : Spectrum) (J : ℕ) :=
  (K.gridHeat β ha b).L (K.observable d b s z) - K.cutTest ρ D d b ν A χ s z J

theorem Kac.generatorError_eq (K : Kac (Grid N)) (ρ : Plane → ℝ) (D β : ℝ) (ha : 0 < a)
    (d b ν A χ C : ℝ) (s : Finset Frequency) (z : Spectrum) (J : ℕ) :
    K.generatorError ρ D β ha d b ν A χ s z J =
      renormalizedError K β a d b C ν A χ s z + K.cutoffResidual ρ D d b ν A χ C s z J := by
  rw [generatorError,gridHeat,heatSystem_L,cutoffResidual,renormalizedError,sub_add_sub_cancel]
  rfl

variable {ρ : Plane → ℝ} {h : Cutoff ρ} {ha : 0 < a}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {D d b ν A χ T : ℝ} {s : Finset Frequency} {z : Spectrum}

theorem cutoff_error_limit (hn : Tendsto size atTop atTop)
    (hw : χ = 0 ∨ WickApproximation h size K β m D d b C 3)
    (s : Finset Frequency) (z : Spectrum) (ν A : ℝ) :
    Tendsto (fun p : ℕ × ℕ => ∑ σ, (K p.2).gibbs (β p.2) (m p.2) σ *
      |(K p.2).cutoffResidual ρ D d b ν A χ (C p.2) s z p.1 σ|)
      (atTop.curry atTop) (𝓝 0) := by
  rcases hw with rfl|hw
  · apply tendsto_const_nhds.congr'
    rw [EventuallyEq,eventually_curry_iff]
    refine Eventually.of_forall fun J => ?_
    filter_upwards [box_eventually hn s] with n hs
    simp only [Kac.cutoffResidual,Pi.sub_apply,(K n).drift_stable ρ D d b ν A (C n) hs z J,
      sub_self,abs_zero,mul_zero,sum_const_zero]
  have ht := (hw.pair hn s (lapCoeff z)).const_mul |χ|
  rw [mul_zero] at ht
  apply ht.congr'
  rw [EventuallyEq,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1] with J hJ
  filter_upwards [box_eventually hn s,hn.eventually (eventually_ge_atTop (6*J))] with n hs hN
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Kac.cutoffResidual,Pi.sub_apply,(K n).drift_difference h D d b ν A χ _ hs _ hJ hN,
    abs_mul,mul_left_comm |χ|]

namespace Equilibrium
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (hn : Tendsto size atTop atTop) (hT : 0 ≤ T)
    (hr : Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n)))
      (renormalizedError (K n) (β n) a d b (C n) ν A χ s z)) atTop (𝓝 0))
    (hw : χ = 0 ∨ WickApproximation h size K β m D d b C 3)
include hx hn hT hr hw

theorem drift_limit_mean :
    Tendsto (fun p : ℕ × ℕ => ∫ w, peak (occupation (X p.2)
      ((K p.2).generatorError ρ D (β p.2) ha d b ν A χ s z p.1) 0) 0 T w ∂μ p.2)
      (atTop.curry atTop) (𝓝 0) := by
  have hs : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop.curry atTop) atTop := by
    exact fun _ h => eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)
  have he := ((hr.comp hs).const_mul (√(2*T^2+256*T))).add
    ((cutoff_error_limit hn hw s z ν A).const_mul T)
  rw [mul_zero,mul_zero,add_zero] at he
  refine squeeze_zero (fun p => integral_nonneg ((hx p.2).chain.occupation_regular _ _ _ |>.nonneg hT))
    (fun p => ?_) he
  rw [Kac.generatorError_eq _ _ _ _ _ _ _ _ _ _ (C p.2)]
  exact (hx p.2).peak_error hT _ _

theorem drift_limit {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun p : ℕ × ℕ => (μ p.2).real {w | δ < peak (occupation (X p.2)
      ((K p.2).generatorError ρ D (β p.2) ha d b ν A χ s z p.1) 0) 0 T w})
      (atTop.curry atTop) (𝓝 0) := by
  have he := (drift_limit_mean hx hn hT hr hw).div_const δ
  rw [zero_div] at he
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun p => ?_) he
  apply (le_div_iff₀' hδ).mpr
  have H := (hx p.2).chain
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
      ((H.occupation_regular _ _ _).nonneg hT)) (H.peak_int _ hT) δ)
  exact mul_le_mul_of_nonneg_left (measureReal_mono (by intro x hx'; simp only [Set.mem_setOf_eq] at hx' ⊢; exact hx'.le)) hδ.le

end Equilibrium
end Kawasaki
