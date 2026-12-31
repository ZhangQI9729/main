import Kawasaki.WickShift

/-! Continuous-time cutoffs and regular factors on a compact time set. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

def modePath (H : Cutoff ρ) (s : ℝ) (x : C(I,Little H s)) : C(I,Spectrum) :=
  ContinuousMap.comp ⟨coeff H s,continuous_pi (coeff_cont H s)⟩ x

def pathPower (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (sharp : Bool) (J : ℕ) (z : C(I,Spectrum)) :
    C(I,Little H s) :=
  ContinuousMap.comp ⟨_,Chaos.power_cont H s D m sharp J⟩ z

def smoothPath (H : Cutoff ρ) (s : ℝ) (J : ℕ) (x : C(I,Little H s)) : C(I,Little H s) :=
  ContinuousMap.comp ⟨_,smooth_cont H s J⟩ (modePath H s x)

theorem smooth_path_limit (x : C(I,Little H γ)) :
    Tendsto (fun J : ℕ => smoothPath H γ J x) atTop (𝓝 x) := by
  have hu := (compact_smooth H (isCompact_range x.continuous)).comp x
  rw [Set.preimage_range,tendstoUniformlyOn_univ] at hu
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (fun u hu' => tendsto_natCast_atTop_atTop.eventually (hu u hu'))

def factorPath (H : Cutoff ρ) (r : ProductRule γ s C) (j : ℕ)
    (v : C(I,Little H γ)) (w : C(I,Little H s)) : C(I,Little H s) :=
  ContinuousMap.comp ⟨_,product_cont r H j⟩ (v.prodMk w)

def pathTranslate (H : Cutoff ρ) (r : ProductRule γ s C) (m : ℕ) (v : C(I,Little H γ))
    (w : ℕ → C(I,Little H s)) : C(I,Little H s) :=
  ∑ i ∈ range (m+1), m.choose i • factorPath H r (m-i) v (w i)

omit [CompactSpace I] in
theorem pathTranslate_apply (H : Cutoff ρ) (r : ProductRule γ s C) (m : ℕ)
    (v : C(I,Little H γ)) (w : ℕ → C(I,Little H s)) (t : I) :
    pathTranslate H r m v w t = translate r H m (v t) (fun i => w i t) := by
  rw [pathTranslate,ContinuousMap.sum_apply,translate]
  apply sum_congr rfl
  intro i _
  rfl

theorem factorPath_cont (H : Cutoff ρ) (r : ProductRule γ s C) (j : ℕ) :
    Continuous (fun y : C(I,Little H γ) × C(I,Little H s) => factorPath H r j y.1 y.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (product_cont r H j).comp
    ((continuous_fst.fst.eval continuous_snd).prodMk (continuous_fst.snd.eval continuous_snd))

end Wick

end Kawasaki

