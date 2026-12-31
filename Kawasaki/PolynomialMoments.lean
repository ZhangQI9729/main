import Kawasaki.WeakArray

/-! Fixed-cutoff maps on Little preserve finiteness of all moments. -/
open MeasureTheory Finset Filter
noncomputable section
namespace Kawasaki
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ρ : Plane → ℝ} {h : Cutoff ρ} {s : ℝ} {U : Ω → Little h s}

theorem AllLp.hermiteT {f : Ω → C(Torus,ℂ)} (hf : AllLp μ f) (m : ℕ) (c : ℝ) :
    AllLp μ (fun x => Kawasaki.hermiteT m (f x) c) := by
  induction m using Nat.twoStepInduction with
  | zero => exact AllLp.const 1
  | one => exact hf
  | more n hn hn' =>
    exact (hf.mul hn').sub ((AllLp.const (((n:ℂ)+1)*c)).smul hn)

theorem AllLp.lowPass (hu : AllLp μ U) (hm : Measurable U) (J : ℝ) :
    AllLp μ (fun x => Kawasaki.lowPass ρ J (coeff h s (U x))) := by
  have hc (k : Frequency) : AllLp μ (fun x => coeff h s (U x) k) :=
    hu.mono ((coeff_cont h s k).measurable.comp hm).aestronglyMeasurable
      (fun x => coeff_norm _ _ _ k)
  unfold Kawasaki.lowPass trigSum
  exact AllLp.finset _ (fun k _ =>
    ((AllLp.const (cutSymbol ρ J k : ℂ)).mul (hc k)).smul (AllLp.const (charT k)))

theorem AllLp.wickField (hu : AllLp μ U) (hm : Measurable U) (a D : ℝ) (m J : ℕ) :
    AllLp μ (fun x => Kawasaki.wickField h s a D m J (U x)) := by
  have ha := (hu.lowPass hm J).hermiteT m (smoothVariance ρ D J)
  have hc (k : Frequency) : AllLp μ (fun x => wickApprox ρ D m J (coeff h s (U x)) k) := by
    have ht : Measurable (fun x => wickApprox ρ D m J (coeff h s (U x)) k) :=
      (measurable_pi_apply k).comp ((wickApprox_cont _ _ _ _).measurable.comp
        ((continuous_pi (coeff_cont h s)).measurable.comp hm))
    exact fun p hp => (ha p hp).mono ht.aestronglyMeasurable
      (Eventually.of_forall fun _ => fourierT_le _ _)
  unfold Kawasaki.wickField encode
  exact AllLp.finset _ fun k _ => (hc k).smul (AllLp.const (monomial h a k))

omit [IsFiniteMeasure μ] in
theorem AllLp.polyPair (hu : AllLp μ U) (hm : Measurable U) (S : Finset Frequency) (z : Spectrum) :
    AllLp μ (fun x => Kawasaki.polyPair S z (coeff h s (U x))) :=
  hu.mono ((polyPair_cont _ _).measurable.comp
    ((continuous_pi (coeff_cont h s)).measurable.comp hm)).aestronglyMeasurable
    (fun x => by rw [Real.norm_eq_abs]; exact polyPair_le _ _ _ _ _)

end Kawasaki
