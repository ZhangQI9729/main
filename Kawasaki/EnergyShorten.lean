import Kawasaki.EnergyLoadGrid

/-! Precomposition by the inclusion of a shorter closed time interval. -/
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
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}

def includeTime (h : t ≤ T) : C(Window t, Window T) :=
  ⟨fun s => ⟨s,Icc_subset_Icc_right h s.property⟩,continuous_subtype_val.subtype_mk _⟩

def shorten {E : Type} [TopologicalSpace E] (h : t ≤ T) (V : C(Window T,E)) :=
  V.comp (includeTime h)

theorem shorten_cont {E : Type} [TopologicalSpace E] (h : t ≤ T) :
    Continuous (shorten (E := E) h) := by
  unfold shorten
  fun_prop

theorem WickTriple.shorten_to (hw : WickTriple D φ Z W) (h : t ≤ T) :
    WickTriple D φ (shorten h Z) (fun j => shorten h (W j)) :=
  fun j => (shorten_cont h).continuousAt.tendsto.comp (hw j)

theorem include_point (ht' : 0 ≤ t) (h : t ≤ T) (hs : s ∈ Icc 0 t) :
    includeTime h (DPath.point ht' s) = DPath.point (ht'.trans h) s :=
  Subtype.ext ((clipTime_eq hs).trans (clipTime_eq (Icc_subset_Icc_right h hs)).symm)

theorem shorten_eq (ht : 0 ≤ T) (ht' : 0 ≤ t) (h : t ≤ T) (hs : s ∈ Icc 0 t)
    (X : Trajectory T) :
    unfoldPath ht' (shorten h X) s = unfoldPath ht X s :=
  congrArg X (include_point ht' h hs)

theorem shorten_ae (ht : 0 ≤ T) (ht' : 0 ≤ t) (h : t ≤ T) (X : Trajectory T) :
    unfoldPath ht' (shorten h X) =ᵐ[timeLaw t] unfoldPath ht X := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact shorten_eq ht ht' h (Ioc_subset_Icc_self hs) X

theorem FiniteEnergy.shorten_to (hx : FiniteEnergy ht ρ χ X) (ht' : 0 ≤ t) (h : t ≤ T) :
    FiniteEnergy ht' ρ χ (shorten h X) := by
  have he := shorten_ae ht ht' h X
  refine ⟨?_,(hx.2.1.mono_measure (time_le h)).congr ?_,fun hc =>
    ((hx.2.2 hc).mono_measure (time_le h)).ae_eq ?_⟩
  · filter_upwards [he,hx.1.filter_mono (ae_mono (time_le h))] with s hs hs'
    rwa [hs]
  · exact he.symm.mono fun s hs => congrArg gradFull hs
  exact he.symm.mono fun s hs => congrArg (function4 ρ) hs

end Kawasaki.Energy

