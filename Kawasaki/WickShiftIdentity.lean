import Kawasaki.WickTranslate

/-! Apply the binomial identity in the same little spaces as the Wick cutoffs. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}

theorem shift_identity (H : Cutoff ρ) (r : ProductRule γ s C) (D : ℝ) (m : ℕ)
    (hu : RealSpectrum u) (hz : RealSpectrum z) (hJ : 0 < J) :
    Chaos.power H s D m false J (u+z) =
      translate r H m (smoothApprox H γ J u) (fun i => Chaos.power H s D i false J z) := by
  apply coeff_injective H s
  obtain ⟨L,hL⟩ := coeff_additive H s
  rw [Chaos.power_coeff,Chaos.wickPoly,Chaos.smooth_truncation,binomial H hu hz,translate]
  conv_rhs => rw [← hL,map_sum]
  change transform _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_nsmul,map_nsmul,hL]
  apply congrArg (fun x : Spectrum => m.choose i • x)
  symm
  refine product_smooth r (trigSum_smooth _ _) (smooth_hermite (trigSum_smooth _ _) _ _) ?_ ?_ _
  · have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
    rw [smooth_coeff H _ hj,fourierT_trig (H.cut_covers hj _)]
  rw [Chaos.power_coeff,Chaos.wickPoly,Chaos.smooth_truncation]
  rfl

theorem translate_limit {ι : Type*} {l : Filter ι} (H : Cutoff ρ) (r : ProductRule γ s C)
    {v : ι → Little H γ} {w : ι → ℕ → Little H s} {v' : Little H γ} {w' : ℕ → Little H s}
    (hv : Tendsto v l (𝓝 v')) (hw : ∀ i, i ≤ m → Tendsto (fun n => w n i) l (𝓝 (w' i))) :
    Tendsto (fun n => translate r H m (v n) (w n)) l (𝓝 (translate r H m v' w')) := by
  unfold translate
  apply tendsto_finset_sum
  intro i hi
  have h := hv.prodMk_nhds (hw i (Nat.le_of_lt_succ (mem_range.mp hi)))
  exact (((product_cont r H (m-i)).tendsto _).comp h).const_smul (m.choose i)

end Wick

end Kawasaki

