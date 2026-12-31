import Kawasaki.RadiusRemoval

/-! Removal on any measurable realization of the limiting marginals, without assumptions about path correlations. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open Wick
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ρ : Plane → ℝ} {H : Cutoff ρ} {s a d ν A χ D T : ℝ} {μ : Measure (Little H (-1))}
    {X : Ω × ℝ → Little H (-1)} {W : Little H (-1) → Little H (-s)}

theorem StationarySolution.radius_drift {E : Type} [MeasurableSpace E] {Q : Measure E}
    [IsProbabilityMeasure Q] {Y : FieldVersions H E} {U V : WickMap H} {M : ℝ}
    (h : StationarySolution Q Y M a d ν A χ U V) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) (hc : 0 ≤ χ) (hT : 0 ≤ T) (hx : Measurable X)
    (hμ : ∀ t ∈ Set.Icc 0 T, P.map (fun w => X (w,t)) = Q.map (Y.field zero_lt_one 0))
    (S : Finset Frequency) (z : Spectrum) (sharp : Bool) :
    Tendsto (fun J => ∫ w, peak (primitive (fun y =>
      radiusDrift ρ (wickScale a d ν) ν A χ S z sharp J (coeff H (-1) (X y)) -
      driftFunctional H (-1) (-(1/8)) ν A χ S z (X y) (V (X y)))) 0 T w ∂P) atTop (𝓝 0) := by
  apply radius_removal hT hx hμ
  rcases hc.eq_or_lt with h0 | hc
  · exact Or.inl h0.symm
  have hv := (h.powers hc.ne').2.1
  exact Or.inr ⟨hv,stationary_radius h ha hd hν hc (by norm_num) (by norm_num) hv⟩

end Kawasaki

