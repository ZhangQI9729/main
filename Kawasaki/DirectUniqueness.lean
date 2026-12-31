import Kawasaki.DirectDrivers

/-! Pathwise uniqueness and law of the joint process on the whole half-line. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.MartingaleSolution
open Comparison ProbeMartingales
open RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ D T M a d : ℝ}
    {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {R : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {𝓕 : Filtration ℝ m} {𝓖 : Filtration ℝ m'} {Y : FieldVersions H W} {Y' : FieldVersions H W'}
    {G L : W × ℝ → Rough H} {G' L' : W' × ℝ → Rough H}
variable (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L)
    (g : MartingaleSolution R 𝓖 Y' M a d ν A χ G' L')
include h

theorem pathwise {Y' : FieldVersions H W} {G' L' : W × ℝ → Rough H}
    {𝓖 : Filtration ℝ m} {B : RealMode → ℝ → W → ℝ}
    (h' : MartingaleSolution P 𝓖 Y' M a d ν A χ G' L')
    (hν : 0 < ν) (h0 : Y.initial =ᵐ[P] Y'.initial)
    (hn : ∀ i t, 0 ≤ t → ∀ᵐ w ∂P,
      OU.amplitude a d i * B i t w = processMP Y L ν A χ (probe i) t w)
    (hn' : ∀ i t, 0 ≤ t → ∀ᵐ w ∂P,
      OU.amplitude a d i * B i t w = processMP Y' L' ν A χ (probe i) t w) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → ∀ s : ℝ, ∀ hs : 0 < s, Y.field hs t w = Y'.field hs t w := by
  have he (n : ℕ) := (on_window h (Nat.cast_nonneg n)).pathwise (Nat.cast_nonneg n)
    (on_window h' (Nat.cast_nonneg n)) hν h0
    (fun i t ht => by
      filter_upwards [hn i t ht.1,hn' i t ht.1] with w hw hw'
      exact hw.symm.trans hw')
  filter_upwards [ae_all_iff.mpr he] with w hw t ht
  exact hw ⌈t⌉₊ t ⟨ht,Nat.le_ceil t⟩

include g in
theorem same_path (hν : 0 < ν) (h0 : P.map Y.initial = R.map Y'.initial)
    {s : ℝ} (hs : 0 < s) (ht : 0 ≤ T) :
    P.map (Y.path hs T) = R.map (Y'.path hs T) :=
  (on_window h ht).same_path (on_window g ht) ht hν h0 hs

omit [IsProbabilityMeasure P] h in
theorem joint_version {B : RealMode → ℝ → W → ℝ} {V : WickMap H}
    (ha : 0 < a) (hd : 0 < d)
    (he : ∀ᵐ w ∂P, ∀ p t, 0 ≤ t →
        processMP Y L ν A χ p t w = fieldMP Y V ν A χ p t w)
    (hn : ∀ᵐ w ∂P, ∀ i t, 0 ≤ t →
        OU.amplitude a d i * B i t w = processMP Y L ν A χ (probe i) t w) :
    P.map (fun w => (OU.spectra Y w,fun i (t : ℝ≥0) => B i t w)) =
      P.map (OU.joint Y (fieldMP Y V ν A χ) a d) := by
  apply Measure.map_congr
  filter_upwards [he,hn] with w hw hnw
  refine Prod.ext rfl (funext fun i => funext fun t => ?_)
  apply mul_left_cancel₀ (OU.amplitude_pos ha hd i).ne'
  exact ((hnw i t t.property).trans (hw _ _ t.property)).trans
    (mul_inv_cancel_left₀ (OU.amplitude_pos ha hd i).ne' _).symm

include g in
theorem joint_law {B : RealMode → ℝ → W → ℝ} {B' : RealMode → ℝ → W' → ℝ}
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (h0 : P.map Y.initial = R.map Y'.initial)
    (hn : ∀ᵐ w ∂P, ∀ i t, 0 ≤ t →
        OU.amplitude a d i * B i t w = processMP Y L ν A χ (probe i) t w)
    (hn' : ∀ᵐ w ∂R, ∀ i t, 0 ≤ t →
        OU.amplitude a d i * B' i t w = processMP Y' L' ν A χ (probe i) t w) :
    P.map (fun w => (OU.spectra Y w,fun i (t : ℝ≥0) => B i t w)) =
      R.map (fun w => (OU.spectra Y' w,fun i (t : ℝ≥0) => B' i t w)) := by
  obtain ⟨_,V,hy,_,hb,he⟩ := h.drivers
  obtain ⟨_,V',hy',_,hb',he'⟩ := g.drivers
  rw [joint_version ha hd he hn,joint_version ha hd he' hn']
  by_cases hc : χ = 0
  · subst χ
    exact OU.joint_law hy hy' ha hd hb hb' (fun _ => ae_of_all _ fun _ _ _ => rfl)
      (fun _ => ae_of_all _ fun _ _ _ => rfl) h0
  exact Comparison.joint_law hy hy' ha hd hν hc hb hb' (fun _ => ae_of_all _ fun _ _ _ => rfl)
    (fun _ => ae_of_all _ fun _ _ _ => rfl) h0

end Kawasaki.MartingaleSolution

