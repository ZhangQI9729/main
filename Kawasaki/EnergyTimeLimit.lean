import Kawasaki.EnergyMixedLimit

/-! Convergence in the time L¹ space used in the mode equations. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {a d : ℝ} {φ₁ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ} {U V R₀ : ℝ → ℝ}

structure TimeLimit (T : ℝ) (F : ℕ → ℝ → ℝ) (U : ℝ → ℝ) : Prop where
  seq : ∀ n, Integrable (F n) (timeLaw T)
  target : Integrable U (timeLaw T)
  conv : Tendsto (fun n => (seq n).toL1 _) atTop (𝓝 (target.toL1 _))

theorem TimeLimit.of_bound (hF : ∀ n, Integrable (F n) (timeLaw T))
    (hR : Integrable R₀ (timeLaw T))
    (hb : ∀ᶠ n in atTop, ∀ᵐ t ∂timeLaw T, |F n t| ≤ R₀ t)
    (hu : ∀ᵐ t ∂timeLaw T, Tendsto (fun n => F n t) atTop (𝓝 (U t))) :
    TimeLimit T F U := by
  have he : ∀ᵐ t ∂timeLaw T, |U t| ≤ R₀ t := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hb
    filter_upwards [hu,ae_all_iff.mpr fun n => hN (n+N) (by omega)] with t ht ht'
    exact le_of_tendsto' (ht.abs.comp (tendsto_add_atTop_nat N)) ht'
  have hU : Integrable U (timeLaw T) :=
    hR.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun n => (hF n).aestronglyMeasurable) hu)
      (by simpa only [Real.norm_eq_abs] using he)
  refine ⟨hF,hU,?_⟩
  rw [tendsto_iff_dist_tendsto_zero,← integral_zero (μ := timeLaw T) (G := ℝ)]
  simp_rw [packed_dist]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => ((hF n).sub hU).abs.aestronglyMeasurable)
    ?_ (hR.add hR) ?_
  · filter_upwards [hb] with n hn
    filter_upwards [hn,he] with s hs hs'
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add hs hs')
  exact hu.mono fun t ht => by simpa using (ht.sub_const (U t)).abs

end Kawasaki.Energy

