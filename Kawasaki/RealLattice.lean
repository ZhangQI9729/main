import Kawasaki.IntegerLattice
import Kawasaki.CriticalGridRadius

/-! Real-radius version of l:mom. Both the sharp and the smooth cutoff are applied on the original finite grid. -/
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
open Wick
variable {s p D : ℝ} {j : ℕ} {q : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {Φ : ProbabilityMeasure Spectrum} {W : Type} [MeasurableSpace W]
    {P : Measure W} [IsProbabilityMeasure P] {Y : FieldVersions H W}
    {U V : WickMap H}

def RealLatticeWick (H : Cutoff ρ) (K : ∀ n, Kac (Grid (size n)))
    (q : ∀ n, ProbabilityMeasure (Config (Grid (size n)))) (D d b : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ p : ℝ, 1 ≤ p → ∀ j : ℕ, j ≤ 3 → ∀ sharp : Bool,
    Tendsto (fun R : ℝ => limsup (fun n => eLpNorm
      (fun σ => extendField H (-s) ((K n).radiusError ρ D d b j sharp R σ))
      (ENNReal.ofReal p) (q n).toMeasure) atTop) atTop (𝓝 0)

theorem LatticeMoments.real_cut (h : LatticeMoments H K q (wickScale a d ν) d b)
    (hn : Tendsto size atTop atTop) (hb : b = 1/2)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ)
    (hq : StationarySolution P Y M a d ν A χ U V)
    (hl : WeakLimit (Ω := fun n => Config (Grid (size n))) (fun n => (q n).toMeasure)
      (observedField H (-1) K d b) P (Y.field zero_lt_one 0)) :
    RealLatticeWick H K q (wickScale a d ν) d b := by
  intro s hs p hp j hj sharp
  obtain ⟨_,_,_,hs'⟩ := stationary_cutoffs hq ha hd hν hc (m := j) (by omega)
  obtain ⟨F,hF,_⟩ := hs' s hs
  have hr := stationary_radius hq ha hd hν hc (by omega : j ≤ 4) hs hF
  have he := hr.array (L := latticePower H K s d b j) hF hl h.first_moments hp
    (h.integer_cut hn hb hs hp hj) sharp
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  apply limsup_congr
  filter_upwards [hn.eventually (eventually_ge_atTop (j*⌈2*R⌉₊))] with n hN
  apply congrArg (fun f => eLpNorm f (ENNReal.ofReal p) (q n).toMeasure)
  funext σ
  simp only [latticePower,Pi.sub_apply,Function.comp_apply,observedField,Kac.radiusError,
    extendField_sub,radiusCut,Chaos.radius_grid H _ _ _ _ hR hN]

end Kawasaki

