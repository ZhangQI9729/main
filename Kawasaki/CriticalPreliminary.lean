import Kawasaki.NoiseUniform

/-! l:criticalmom for all times and all grids on which the stationary response is defined. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hx : ∀ n, Chain ((K n).auxStationary (β n) (fluct_pos hd (1/2) (size n)).le
      (m n) (hv n) (hp n)) (μ n) (X n))



include hx in
private theorem norm_observation (n : ℕ)
    (hv' : Stable (K n) (fluctScale d (1/2) (mesh (size n))) 1)
    (G : State (size n) → Grid (size n) → ℝ) (hG : Continuous G) (p : ℝ) (t : ℝ) :
    let F t := G ∘ observed (K n) (β n) 1 (fluctScale d (1/2) (mesh (size n)))
      (amplitude d (1/2) (mesh (size n))) (X n) t
    AllLp (μ n) (F t) ∧
      lpNorm (F t) (ENNReal.ofReal p) (μ n) = lpNorm (F 0) (ENNReal.ofReal p) (μ n) := by
  intro F
  let δ := amplitude d (1/2) (mesh (size n))
  have ht := observed_stationary (hx n) 1 δ t
  have h₀ := observed_stationary (hx n) 1 δ 0
  have hm : AEStronglyMeasurable (F t) (μ n) := (hG.measurable.comp ht.1).aestronglyMeasurable
  have hm₀ : AEStronglyMeasurable (F 0) (μ n) := (hG.measurable.comp h₀.1).aestronglyMeasurable
  constructor
  · exact (observed_mem (hx n) hv' δ t hG.norm).mono hm (C := 1) (fun w => by simp [F,δ])
  rw [← lpNorm_norm hm,← lpNorm_norm hm₀]
  unfold F
  simp only [Function.comp_apply]
  rw [lp_map ht.1 hG.norm,lp_map h₀.1 hG.norm,ht.2]

include h hf hn ha hg hd hm hk hβ hx in
theorem critical_preliminary_uniform {p : ℝ} (hp' : 1 ≤ p) :
    let Y n := criticalY (K n) (β n) d (X n)
    let U n t := (K n).gridX d (1/2) ∘ X n t
    let valid n := Stable (K n) (fluctScale d (1/2) (mesh (size n))) 1
    (∀ᶠ n in atTop, valid n) ∧
      ∃ C, 0 < C ∧ ∀ n, valid n → ∀ t, AllLp (μ n) (Y n t) ∧ AllLp (μ n) (U n t) ∧
        lpNorm (Y n t) (ENNReal.ofReal p) (μ n) + lpNorm (U n t) (ENNReal.ofReal p) (μ n) ≤
          C * width (size n) := by
  intro Y U valid
  obtain ⟨_,_,_,_,hf'⟩ := h.critical_scale hf hn ha hg hd hm hk hβ
  obtain ⟨C,hC,he⟩ := h.critical_preliminary hf hn ha hg hd hm hk hβ hx hp'
  have hw (n) := zero_lt_one.trans_le (width_one (size n))
  let value n := (lpNorm (Y n 0) (ENNReal.ofReal p) (μ n) +
    lpNorm (U n 0) (ENNReal.ofReal p) (μ n)) / width (size n)
  obtain ⟨D,hD,hd'⟩ := all_of_tail (u := value) hC
    (he.mono (fun n hi => (div_le_iff₀ (hw n)).mpr (hi 0)))
  refine ⟨hf'.mono fun _ h' => h'.stable,D,hD,?_⟩
  intro n hv' t
  obtain ⟨hy,hy'⟩ := norm_observation (hd := hd) hx n hv' Prod.snd continuous_snd p t
  obtain ⟨hu,hu'⟩ := norm_observation (hd := hd) hx n hv'
    ((K n).gridX d (1/2) ∘ Prod.fst) (continuous_of_discreteTopology.comp continuous_fst) p t
  exact ⟨hy,hu,le_trans (le_of_eq (congrArg₂ (· + ·) hy' hu')) ((div_le_iff₀ (hw n)).mp (hd' n))⟩

end Kawasaki.RadialProfile

