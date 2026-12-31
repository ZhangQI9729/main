import Kawasaki.PhysicalEntropy
import Kawasaki.RadiusIntegrated

/-! l:entropy-transfer (iii) for arbitrary real cutoff radii under the sole entropy bound on the initial laws. -/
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
    {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {T : ℝ} {Λ : ℕ → Type} [∀ n, MeasurableSpace (Λ n)] {γ : ∀ n, Measure (Λ n)}
    [∀ n, IsProbabilityMeasure (γ n)] {Z : ∀ n, ℝ → Λ n → Config (Grid (size n))}
    {ℓ : ∀ n, (heatArray K β ha b n).Schedule}


theorem RadialProfile.entropy_radius
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hg : 0 < g)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A)
    (hb : EntropyBound (fun n => (K n).canonical (β n) (m n) (hv n) (hp n)) π)
    (hz : ∀ n, Chain (ℓ n) (γ n) (Z n))
    (hr : ∀ n, (ℓ n).Runs 0) (hi : ∀ n, (γ n).map (Z n 0) = (π n).toMeasure) (hT : 0 ≤ T) :
    let ν := moment2 F / (4*a*g^2)
    ∀ (p : Probe) (sharp : Bool) (δ : ℝ), 0 < δ →
      Tendsto (fun J => limsup (fun n => (γ n).real {w | δ < peak (occupation (Z n)
        ((K n).radiusGeneratorError ρ (wickScale a d ν) (β n) ha d b ν A (coupling a d b)
          p.support p.z sharp J) 0) 0 T w}) atTop) atTop (𝓝 0) := by
  intro ν p sharp δ hδ
  obtain ⟨Ω,mΩ,μ,hμ,X,hx,_⟩ := dynamical_limit h hf H hn ha hd hg hv hp hm hk ht
  have hb' : Equilibrium.InitialBound hx π := hb
  obtain ⟨η,hη,hc,_,he⟩ := hb'.realize
  let err (i : ℝ × ℕ) := (K i.2).radiusGeneratorError ρ (wickScale a d ν) (β i.2)
    ha d b ν A (coupling a d b) p.support p.z sharp i.1
  let event (i : ℝ × ℕ) := {w | δ < peak (occupation (X i.2) (err i) 0) 0 T w}
  have ht' : Tendsto (fun i : ℝ × ℕ => (μ i.2).real (event i))
      (atTop.curry atTop) (𝓝 0) := by
    have hu := ((Equilibrium.integrated_real hx h hf H hn hd hg hm hk ht
      hT p.support p.z sharp hδ).1).div_const δ
    rw [zero_div] at hu
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) hu
    apply (le_div_iff₀' hδ).mpr
    have hX := (hx i.2).chain
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
      ((hX.occupation_regular _ _ _).nonneg hT)) (hX.peak_int _ hT) δ)
    exact mul_le_mul_of_nonneg_left (measureReal_mono (by
      intro w hw; simp only [event,mem_setOf_eq] at hw ⊢; exact hw.le)) hδ.le
  apply real_limsup (u := fun i => (γ i.2).real {w | δ < peak (occupation (Z i.2)
    (err i) 0) 0 T w}) (fun _ => measureReal_nonneg)
  exact (he.transfer Prod.snd event ht').congr fun i =>
    (hx i.2).chain.tilt_peak (hz i.2) (fun _ _ => rfl) (hr i.2) (hc i.2) (hi i.2) hT _ _

end Kawasaki

