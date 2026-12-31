import Kawasaki.DualWick
import Kawasaki.WeakTests

/-! Martingale tests stated directly by classical distributional evaluation and gradients. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

def Probe.distributionMP (p : Probe) (ν A χ : ℝ) (D : ℝ → W → ClassicalDual)
    (L : W × ℝ → Rough H) (t : ℝ) (w : W) :=
  ((D t w).eval p.test).re - ((D 0 w).eval p.test).re -
  ∫ u in (0:ℝ)..t, p.weakDrift ν A χ (D u w) (classical (fromLittle H (1/8) (L (w,u))))

def Probe.bracketCoeff (p q : Probe) (a d : ℝ) :=
  1/(a*d^2) * ∑ i, ∫ v, axisDerivative i (fun x => (p.test.val x).re) v *
    axisDerivative i (fun x => (q.test.val x).re) v ∂haarTorus

def DualIdentities (P : Measure W) (𝓕 : Filtration ℝ m) (D : ℝ → W → ClassicalDual)
    (L : W × ℝ → Rough H) (a d ν A χ T : ℝ) : Prop :=
  ∃ N : Probe → ℝ → W → ℝ,
    (∀ p, ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, N p t w = p.distributionMP ν A χ D L t w) ∧
    (∀ p, N p 0 = 0 ∧ (∀ᵐ w ∂P, ContinuousOn (fun t => N p t w) (Icc 0 T)) ∧
      OnWindow P 𝓕 T (N p)) ∧
    ∀ p q, OnWindow P 𝓕 T (corrected (N p) (N q) (p.bracketCoeff q a d))

omit [IsProbabilityMeasure P] in
theorem DualIdentities.of_MP
    (hc : ∀ p : Probe, ∀ᵐ w ∂P, ContinuousOn (fun t => p.distributionMP ν A χ D L t w) (Icc 0 T))
    (hm : ∀ p : Probe, OnWindow P 𝓕 T (p.distributionMP ν A χ D L))
    (hb : ∀ p q : Probe, OnWindow P 𝓕 T (corrected (p.distributionMP ν A χ D L)
      (q.distributionMP ν A χ D L) (p.bracketCoeff q a d))) :
    DualIdentities P 𝓕 D L a d ν A χ T := by
  refine ⟨fun p => p.distributionMP ν A χ D L,fun _ => ae_of_all _ fun _ _ _ => rfl,
    fun p => ⟨?_,hc p,hm p⟩,hb⟩
  ext
  simp [Probe.distributionMP]

theorem OnWindow.square {N : ℝ → W → ℝ} {c : ℝ} (h : OnWindow P 𝓕 T (corrected N N c))
    {t : ℝ} (ht : t ∈ Icc 0 T) : Integrable (fun w => N t w ^ 2) P := by
  have hi := Martingale.integrable h t
  rw [clipTime_eq ht] at hi
  convert hi.add (integrable_const (t*c)) using 1
  ext
  simp only [Pi.add_apply,corrected,sub_add_cancel,sq]

theorem Probe.distribution_congr (p : Probe) {w : W} {t : ℝ} (ht : t ∈ Icc 0 T)
    (he : ∀ r ∈ Icc 0 T, Y.asDual r w = D r w) :
    p.distributionMP ν A χ D L t w = p.weakMP ν A χ Y L t w := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  rw [distributionMP,weakMP,he _ ht,he 0 h0]
  congr 1
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [he u ⟨hu.1.le,hu.2.trans ht.2⟩]

end Kawasaki

