import Kawasaki.PhysicalDrift

/-! §6, l:integrated-drift (i), including the iterated limsup in e:driftlimit. -/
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

theorem integrated {T : ℝ} (hT : 0 ≤ T) (s : Finset Frequency) (z : Spectrum)
    {δ : ℝ} (hδ : 0 < δ) :
    let ν := moment2 F / (4*a*g^2)
    let err n J := peak (occupation (X n)
      ((K n).generatorError ρ (wickScale a d ν) (β n) ha d b ν A (coupling a d b) s z J) 0) 0 T
    Tendsto (fun p : ℕ × ℕ => ∫ w, err p.2 p.1 w ∂μ p.2) (atTop.curry atTop) (𝓝 0) ∧
    Tendsto (fun J => limsup (fun n => (μ n).real {w | δ < err n J w}) atTop)
      atTop (𝓝 0) := by
  intro ν err
  have he := model_estimates hc h hf H hn hd hg hm hk ht
  have hd' := h.drift hf hn ha hd hg (fun n => (hc n).valid)
    (fun n => (hc n).parity) hm hk ht s z
  refine ⟨drift_limit_mean (h := H) hc hn hT hd' ?_,?_⟩
  · exact or_iff_not_imp_left.mpr fun ne => (he.wick ne 3 (by simp)).first
  have hu := he.drift T hT ⟨s,z⟩ δ hδ
  exact Kawasaki.iter_limsup (u := fun i => (μ i.2).real {w | δ < err i.2 i.1 w})
    (fun _ => measureReal_nonneg)
    (fun _ hε => eventually_curry_iff.mp (hu.eventually (ge_mem_nhds hε)))

end Equilibrium

end Kawasaki

