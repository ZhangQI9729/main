import Kawasaki.FieldHistory

/-! Stationary Wick powers on the common probability space from
p:ctight, in the exact L⁸ time space of e:solutionwick. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {b a d D : ℝ} {ha : 0 < a}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W} {r : ℕ}

abbrev FieldVersions.base (Y : FieldVersions H W) (u : W × ℝ) :=
  Y.state zero_lt_one u.2 u.1

def SolutionWick (P : Measure W) (Y : FieldVersions H W) (D : ℝ) (r : ℕ)
    (F : Little H (-1) → Little H (-(1/8))) :=
  ∀ T : ℝ, 0 ≤ T →
    (∀ᵐ w ∂P, MemLp (fun t => F (Y.base (w,t))) 8 (volume.restrict (Ioc 0 T))) ∧
    TendstoInMeasure P (fun J => asTimeLp (volume.restrict (Ioc 0 T)) 8
      (wickField H (-1) (-(1/8)) D r J ∘ Y.base)) atTop
        (asTimeLp (volume.restrict (Ioc 0 T)) 8 (F ∘ Y.base))

theorem WickVersion.solution {F : Little H (-1) → Little H (-(1/8))}
    (hw : WickVersion (P.map (Y.field zero_lt_one 0)) D r F)
    (hu : AllLp (P.map (Y.field zero_lt_one 0)) (fun x => x))
    (hl : ReversibleLaw P (Y.field zero_lt_one)) :
    SolutionWick P Y D r F := by
  intro T _
  haveI : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
  exact hw.spacetime hu (Y.joint zero_lt_one)
    (ae_of_all _ (FieldVersions.marginal hl)) (by norm_num)

namespace Equilibrium.CommonLimit
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {φ : ℕ → ℕ} (hl : CommonLimit hx d φ P Y) (hφ : Tendsto φ atTop atTop)
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b))
include hl hφ hX

theorem sobolev :
    Integrable (fun x => ∑' k, sobTerm (-1) (coeff H (-1) x) k)
      (P.map (Y.field zero_lt_one 0)) := by
  have hs : (0:ℝ) < 1/2 := by norm_num
  have hu := (hl.moments hφ hX hs).sobolev measurable_id (show (-1:ℝ) < -(1/2) by norm_num)
  have hm := (Y.measurable hs 0).aemeasurable (μ := P)
  have hn := (Y.measurable zero_lt_one 0).aemeasurable (μ := P)
  have he (w) := Y.consistent hs zero_lt_one w (le_refl 0)
  have hme (s : ℝ) : Measurable (fun x : Little H s => ∑' k, sobTerm (-1) (coeff H s x) k) := by
    have hf (k) : Measurable (fun x : Little H s => sobTerm (-1) (coeff H s x) k) :=
      measurable_const.mul ((coeff_cont _ _ _).measurable.norm.pow_const _)
    have ht := (Measurable.ennreal_tsum (fun k => (hf k).ennreal_ofReal)).ennreal_toReal
    simpa only [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (sobTerm_nonneg _ _ _)] using ht
  rw [integrable_map_measure (hme (-1)).aestronglyMeasurable hn]
  rw [integrable_map_measure (hme (-(1/2))).aestronglyMeasurable hm] at hu
  exact hu.congr (ae_of_all _ fun w => by simp only [Function.comp_apply,he])

theorem stationary_wick (hn : Tendsto size atTop atTop)
    (hw : StaticApproximation H size K β m D d b C r) :
    ∃ (U : Little H (-1) → Spectrum) (F : Little H (-1) → Little H (-(1/8))),
      SharedWick (P.map (Y.field zero_lt_one 0)) D r U ∧
      WickVersion (P.map (Y.field zero_lt_one 0)) D r F ∧ (∀ x, coeff H _ (F x) = U x) ∧
      ProgMeasurable Y.history (fun t w => F (Y.state zero_lt_one t w)) ∧
      SolutionWick P Y D r F ∧ WickL1 (P.map (Y.field zero_lt_one 0)) D r F ∧
      Integrable (fun x => ∑' k, sobTerm (-1) (coeff H _ (F x)) k)
        (P.map (Y.field zero_lt_one 0)) := by
  obtain ⟨U,hU⟩ := hl.wick hφ hn hX hw
  obtain ⟨F,hF,he⟩ := hU.2 (1/8) (by norm_num)
  have hu := hl.moments hφ hX zero_lt_one
  exact ⟨U,F,hU,hF,he,hF.progressive (Y.adapted zero_lt_one) (Y.state_cont zero_lt_one),
    hF.solution hu (hl.law zero_lt_one),hF.first hu,hF.moments.sobolev hF.meas (by norm_num)⟩

end Equilibrium.CommonLimit
end Kawasaki
