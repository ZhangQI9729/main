import Kawasaki.ObservedUniform

/-! l:energyp and l:criticalreg on the original two-sided auxiliary spin process. -/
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
def criticalY {N : ℕ} {Ω : Type} (K : Kac (Grid N)) (β d : ℝ)
    (X : ℝ → Ω → Config (Grid N)) :=
  remainder K β 1 (fluctScale d (1/2) (mesh N)) (amplitude d (1/2) (mesh N)) X

def energyMoment {N : ℕ} (K : Kac (Grid N)) (d : ℝ) (p : ℕ) (y : Grid N → ℝ) :=
  diss K (fluctScale d (1/2) (mesh N)) p y + momentGrid y (p+2)

def sobMoment {N : ℕ} (r : ℝ) (y : Grid N → ℝ) := (√(gridHSq (3/2) (cx y)))^r

include h hf hn ha hg hd hm hk hβ hx

theorem critical_remainder {ρ : Plane → ℝ} (H : Cutoff ρ) {p : ℕ} {r : ℝ}
    (hpe : Even p) (hp' : 2 ≤ p) (hr : 1 ≤ r) :
    let Y n := criticalY (K n) (β n) d (X n)
    let valid n := Stable (K n) (fluctScale d (1/2) (mesh (size n))) 1
    (∀ᶠ n in atTop, valid n) ∧
      ∃ C, 0 < C ∧ ∀ n, valid n → ∀ t,
        AllLp (μ n) (fun w => energyMoment (K n) d p (Y n t w)) ∧
        AllLp (μ n) (fun w => sobMoment r (Y n t w)) ∧
        (∫ w, energyMoment (K n) d p (Y n t w) ∂μ n) ≤ C ∧
        (∫ w, sobMoment r (Y n t w) ∂μ n) ≤ C := by
  intro Y valid
  obtain ⟨_,_,_,_,hs⟩ := h.critical_scale hf hn ha hg hd hm hk hβ
  refine ⟨hs.mono (fun _ hu => hu.stable),?_⟩
  obtain ⟨P,⟨⟨U,hU,hu⟩,⟨V,hV,hv⟩⟩,hl⟩ := h.observed_ensemble hf hn ha hg hd hm hk hβ hx
    (G := fun size K _ _ d _ P =>
      (∃ U, 0 < U ∧ ∀ᶠ n in atTop, (∫ w, energyMoment (K n) d p w.2 ∂P n) ≤ U) ∧
      (∃ V, 0 < V ∧ ∀ᶠ n in atTop, (∫ w, sobMoment r w.2 ∂P n) ≤ V))
    (fun S => ⟨S.energyp H hpe hp',S.criticalreg H hr⟩)
  let E (n) (w : State (size n)) := energyMoment (K n) d p w.2
  let G (n) (w : State (size n)) := sobMoment r w.2
  have he (n) : Continuous (E n) := by
    unfold E energyMoment diss Auxiliary.bond momentGrid av Kac.apply; fun_prop
  have hg (n) : Continuous (G n) := by
    apply Continuous.rpow_const _ (fun _ => Or.inr (zero_le_one.trans hr))
    apply Continuous.sqrt
    simp only [sob_hat]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul
      (((hat_smooth _ i).continuous.comp continuous_snd).norm.pow 2)
  obtain ⟨A,hA,ha⟩ := uniform_integral (hd := hd) hx he (θ := fun _ => 1) hU (by
    filter_upwards [hu,hl] with n h₁ h₂
    unfold measurements
    rw [← integral_map (h₂ 0).1.aemeasurable (he n).aestronglyMeasurable,(h₂ 0).2]
    exact h₁)
  obtain ⟨B,hB,hb⟩ := uniform_integral (hd := hd) hx hg (θ := fun _ => 1) hV (by
    filter_upwards [hv,hl] with n h₁ h₂
    unfold measurements
    rw [← integral_map (h₂ 0).1.aemeasurable (hg n).aestronglyMeasurable,(h₂ 0).2]
    exact h₁)
  exact ⟨max A B,hA.trans_le (le_max_left _ _),fun n h t =>
    ⟨(ha n h t).1,(hb n h t).1,(ha n h t).2.trans (le_max_left _ _),
      (hb n h t).2.trans (le_max_right _ _)⟩⟩

end Kawasaki.RadialProfile

