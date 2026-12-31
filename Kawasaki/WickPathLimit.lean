import Kawasaki.WickPaths

/-! Translation identities and convergence in the uniform path norm. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

omit [CompactSpace I] in
theorem shift_path (H : Cutoff ρ) (r : ProductRule γ s C) (D : ℝ) (m : ℕ)
    {v : C(I,Little H γ)} {Z : C(I,Spectrum)}
    (hr : ∀ t, RealSpectrum (coeff H γ (v t)) ∧ RealSpectrum (Z t)) (hJ : 0 < J) :
    pathPower H s D m false J (modePath H γ v + Z) =
      pathTranslate H r m (smoothPath H γ J v) (fun i => pathPower H s D i false J Z) := by
  apply ContinuousMap.ext
  intro t
  rw [pathTranslate_apply]
  exact shift_identity H r D m (hr t).1 (hr t).2 hJ

theorem translate_path_limit (H : Cutoff ρ) (r : ProductRule γ s C)
    {v : C(I,Little H γ)} {Z : C(I,Spectrum)} {W : ℕ → C(I,Little H s)}
    (hr : ∀ t, RealSpectrum (coeff H γ (v t)) ∧ RealSpectrum (Z t))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hw : ∀ i, i ≤ m →
      Tendsto (fun n => pathPower H s D i false (φ n) Z) atTop (𝓝 (W i))) :
    Tendsto (fun n => pathPower H s D m false (φ n) (modePath H γ v + Z)) atTop
      (𝓝 (pathTranslate H r m v W)) := by
  have ht : Tendsto (fun n => pathTranslate H r m (smoothPath H γ (φ n) v)
      (fun i => pathPower H s D i false (φ n) Z)) atTop (𝓝 (pathTranslate H r m v W)) := by
    unfold pathTranslate
    apply tendsto_finset_sum
    intro i hi
    have he := ((smooth_path_limit v).comp hφ).prodMk_nhds
      (hw i (Nat.le_of_lt_succ (mem_range.mp hi)))
    exact (((factorPath_cont H r (m-i)).tendsto _).comp he).const_smul (m.choose i)
  refine ht.congr' ?_
  filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with n hn
  exact (shift_path H r D m hr hn).symm

omit [CompactSpace I] in
theorem pathPower_cont (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (sharp : Bool) (J : ℕ) :
    Continuous (pathPower (I := I) H s D m sharp J) :=
  ContinuousMap.continuous_postcomp ⟨_,Chaos.power_cont _ _ _ _ _ _⟩

end Wick

end Kawasaki

