import Kawasaki.DifferenceModes

/-! A deterministic uniqueness theorem on every finite window,
with no assumption of stationarity or common filtration. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {x y u₁ u₂ v₁ v₂ : ℝ → Rough H} {T M : ℝ} {φ : ℕ → ℕ}

open RealMode

def FixedMass (x : ℝ → Rough H) (T M : ℝ) := ∀ t ∈ Icc 0 T,
    coeff H roughOrder (x t) 0 = M ∧ RealSpectrum (coeff H roughOrder (x t))

def Matching (ν A χ T : ℝ) (x y v₁ v₂ : ℝ → Rough H) :=
  x 0 = y 0 ∧ ∀ i t, t ∈ Icc 0 T → obs ν A χ i x v₁ t = obs ν A χ i y v₂ t

theorem mode_difference (h : Regular T D φ x u₁ v₁) (h' : Regular T D φ y u₂ v₂)
    (he : Matching ν A χ T x y v₁ v₂) (ht : t ∈ Icc 0 T) (i : RealMode) :
    RealMode.read (coeff H roughOrder (x t) - coeff H roughOrder (y t)) i =
      -rate i * ∫ r in Ioc 0 t, relax (ν*rate i^2) t r * RealMode.read (source χ A x y v₁ v₂ r) i := by
  rw [read_sub]
  let L (r) := velocity ν A χ i (x r) (v₁ r) - velocity ν A χ i (y r) (v₂ r)
  have hi : Integrable L (timeLaw t) :=
    ((vel_int h ν A χ i).sub (vel_int h' ν A χ i)).mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
  refine variation (X := fun r => mode i (x r)-mode i (y r)) ht.1 hi ?_
    (vel_sub ν A χ i x y v₁ v₂)
  intro r hr
  have hm := Icc_subset_Icc_right ht.2 hr
  have hh := he.2 i r hm
  rw [obs,obs,he.1] at hh
  rw [show L = _ from rfl,intervalIntegral.integral_sub (vel_interval h ν A χ i hm)
    (vel_interval h' ν A χ i hm)]
  linarith

theorem mild_difference (hν : 0 < ν) (h : Regular T D φ x u₁ v₁) (h' : Regular T D φ y u₂ v₂)
    (hx : FixedMass x T M) (hy : FixedMass y T M) (he : Matching ν A χ T x y v₁ v₂)
    (ht : t ∈ Icc 0 T) :
    MildBound ν t (coeff H roughOrder (x t) - coeff H roughOrder (y t)) (source χ A x y v₁ v₂) := by
  refine from_real_modes hν.le (source_int h h' ht.2 χ A)
    (source_real h h' ht.2 (fun r hr => (hx _ (Icc_subset_Icc_right ht.2 hr)).2)
      (fun r hr => (hy _ (Icc_subset_Icc_right ht.2 hr)).2) χ A)
    (real_sub (hx t ht).2 (hy t ht).2) ?_ (mode_difference h h' he ht)
  rw [Pi.sub_apply,(hx t ht).1,(hy t ht).1,sub_self]

theorem matching_paths (hν : 0 < ν) (ht : 0 ≤ T) (hφ : StrictMono φ)
    (h : Regular T D φ x u₁ v₁) (h' : Regular T D φ y u₂ v₂)
    (hx : FixedMass x T M) (hy : FixedMass y T M) (he : Matching ν A χ T x y v₁ v₂) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  apply difference_zero (χ := χ) (A := A) ht hφ h h' (gain_pos hν).le
  intro t hu
  exact positive_gain H hν hu.1 (mild_difference hν h h' hx hy he hu)
    (source_int h h' hu.2 χ A)
    ((forcing_lp h h' χ A).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hu.2) le_rfl))
    (source_bound χ A x y v₁ v₂)

end Kawasaki.Comparison

