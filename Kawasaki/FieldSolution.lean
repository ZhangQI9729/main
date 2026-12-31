import Kawasaki.EquilibriumMP
import Kawasaki.SmoothProfiles

/-! Definition def:martingale on the common realization, with
state-measurable versions of the Wick powers. The scale D is fixed
by e:coeff and the free-field covariance. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {D ν A χ : ℝ} {φ : ℕ → ℕ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W}

def wickScale (a d ν : ℝ) := 2*ν / (1/(a*d^2))

abbrev WickMap (H : Cutoff ρ) := Little H (-1) → Little H (-(1/8))

structure FieldSolution (P : Measure W) (Y : FieldVersions H W) (M a d ν A χ : ℝ)
    (U V : WickMap H) : Prop where
  adapted : ∀ s : ℝ, ∀ hs : 0 < s, StronglyAdapted Y.history (Y.state hs)
  mass : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → ∀ s : ℝ, ∀ hs : 0 < s,
    coeff H (-s) (Y.field hs t w) 0 = (M:ℂ) ∧ RealSpectrum (coeff H (-s) (Y.field hs t w))
  wick : χ ≠ 0 → Measurable U ∧ Measurable V ∧
    SolutionWick P Y (wickScale a d ν) 2 U ∧ SolutionWick P Y (wickScale a d ν) 3 V
  identities : ∀ T, 0 ≤ T → MartingaleIdentities P Y.history (Y.state zero_lt_one)
    (fun t w => V (Y.state zero_lt_one t w)) a d ν A χ T

def StationaryPower (P : Measure W) (Y : FieldVersions H W) (D : ℝ) (r : ℕ) (F : WickMap H) :=
  WickVersion (P.map (Y.field zero_lt_one 0)) D r F ∧
  SharedWick (P.map (Y.field zero_lt_one 0)) D r (coeff H _ ∘ F) ∧
  SolutionWick P Y D r F ∧
  Integrable (fun x => ∑' k, sobTerm (-1) (coeff H _ (F x)) k)
    (P.map (Y.field zero_lt_one 0))

structure StationarySolution (P : Measure W) (Y : FieldVersions H W) (M a d ν A χ : ℝ)
    (U V : WickMap H) : Prop extends FieldSolution P Y M a d ν A χ U V where
  reversible : ∀ s : ℝ, ∀ hs : 0 < s, ReversibleLaw P (Y.field hs)
  moments : ∀ s : ℝ, ∀ hs : 0 < s, AllLp (P.map (Y.field hs 0)) (fun x => x)
  sobolev : Integrable (fun x => ∑' k, sobTerm (-1) (coeff H (-1) x) k)
    (P.map (Y.field zero_lt_one 0))
  powers : χ ≠ 0 → StationaryPower P Y (wickScale a d ν) 2 U ∧
    StationaryPower P Y (wickScale a d ν) 3 V

namespace Equilibrium.CommonLimit
variable {M : ℝ} (hl : CommonLimit hx d φ P Y) (hφ : Tendsto φ atTop atTop)
    (hn : Tendsto size atTop atTop)
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b))
include hl hφ hn hX

theorem power {r : ℕ} (hw : StaticApproximation H size K β m D d b C r) :
    ∃ F, StationaryPower P Y D r F := by
  obtain ⟨U,F,hU,hF,he,_,hw',_,hi⟩ := hl.stationary_wick hφ hX hn hw
  exact ⟨F,hF,show SharedWick _ _ _ (coeff H _ ∘ F) by
    rw [show coeff H _ ∘ F = U from funext he]; exact hU,hw',hi⟩

theorem identify (hd : 0 < d) (hb : b < 1) (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hc : ∀ T, 0 ≤ T → LatticeBracket μ X K β ha d b T)
    (hu : ∀ T, 0 ≤ T → LatticeDrift μ X K β ha ρ (wickScale a d ν) d b ν A χ T)
    {U V : WickMap H} (hw : χ ≠ 0 → StationaryPower P Y (wickScale a d ν) 2 U ∧
      StationaryPower P Y (wickScale a d ν) 3 V) :
    StationarySolution P Y M a d ν A χ U V := by
  refine ⟨⟨fun _ hs => Y.adapted hs,hl.mass hφ hm,fun h => ?_,fun T hT => ?_⟩,
    fun _ hs => hl.law hs,fun _ hs => hl.moments hφ hX hs,hl.sobolev hφ hX,hw⟩
  · obtain ⟨u,v⟩ := hw h
    exact ⟨u.1.meas,v.1.meas,u.2.2.1,v.2.2.1⟩
  · apply hl.mp hφ hT hd hb hn hk (hc T hT) (hu T hT)
    by_cases h : χ = 0
    · rw [h]
      exact remove_linear _ _ _ _ _ _
    exact (hw h).2.2.2.1.removeDrift hT _ _ _

end Equilibrium.CommonLimit
end Kawasaki
