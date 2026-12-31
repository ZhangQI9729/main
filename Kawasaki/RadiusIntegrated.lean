import Kawasaki.RadiusMean
import Kawasaki.PhysicalDrift

/-! l:integrated-drift (i) with the real cutoff parameter, for either choice of multiplier. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem Asymptotics
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
namespace Equilibrium
variable (hc : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hg : 0 < g)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A)
include hc h hf H hn hd hg hm hk ht

open Real

theorem integrated_real {T : ℝ} (hT : 0 ≤ T) (S : Finset Frequency) (z : Spectrum)
    (sharp : Bool) {δ : ℝ} (hδ : 0 < δ) :
    let ν := moment2 F / (4*a*g^2)
    let err n J := peak (occupation (X n)
      ((K n).radiusGeneratorError ρ (wickScale a d ν) (β n) ha d b ν A
        (coupling a d b) S z sharp J) 0) 0 T
    Tendsto (fun i : ℝ × ℕ => ∫ w, err i.2 i.1 w ∂μ i.2) (atTop.curry atTop) (𝓝 0) ∧
    Tendsto (fun J => limsup (fun n => (μ n).real {w | δ < err n J w}) atTop)
      atTop (𝓝 0) := by
  intro ν err
  obtain ⟨_,_,_,hw,_⟩ := Kawasaki.thm_main h hf H hn ha hd hg
    (fun n => (hc n).valid) (fun n => (hc n).parity) hm hk ht
  have hr := h.drift hf hn ha hd hg (fun n => (hc n).valid)
    (fun n => (hc n).parity) hm hk ht S z
  have hh := radius_residual_mean hn H ν A S z sharp (χ := coupling a d b)
    (or_iff_not_imp_left.mpr fun ne => hw (by by_contra hb; exact ne (if_neg hb)))
  have hs : Tendsto (Prod.snd : ℝ × ℕ → ℕ) (atTop.curry atTop) atTop := by
    exact fun _ h => eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)
  have he := ((hr.comp hs).const_mul (√(2*T^2+256*T))).add (hh.const_mul T)
  rw [mul_zero,mul_zero,add_zero] at he
  have hl : Tendsto (fun i : ℝ × ℕ => ∫ w, err i.2 i.1 w ∂μ i.2)
      (atTop.curry atTop) (𝓝 0) := by
    refine squeeze_zero (fun i => integral_nonneg
      ((hc i.2).chain.occupation_regular _ _ _ |>.nonneg hT)) (fun i => ?_) he
    unfold err
    rw [Kac.radius_generator]
    exact (hc i.2).peak_error hT _ _
  refine ⟨hl,real_limsup (u := fun i => (μ i.2).real {w | δ < err i.2 i.1 w})
    (fun _ => measureReal_nonneg) ?_⟩
  have hd' := hl.div_const δ
  rw [zero_div] at hd'
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) hd'
  apply (le_div_iff₀' hδ).mpr
  have hx := (hc i.2).chain
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
    ((hx.occupation_regular _ _ _).nonneg hT)) (hx.peak_int _ hT) δ)
  exact mul_le_mul_of_nonneg_left (measureReal_mono (by
    intro x hx'; simp only [mem_setOf_eq] at hx' ⊢; exact hx'.le)) hδ.le

end Equilibrium

end Kawasaki

