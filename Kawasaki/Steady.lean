import Kawasaki.AuxRemainder
import Kawasaki.StationaryGenerator
import Kawasaki.AllLp

/-! A one-time joint law extracted from the stationary auxiliary
process. The bound on the support need not be uniform in the grid. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
    {h : Chain (K.auxStationary β hQ m hm hp) μ X}

abbrev State (N : ℕ) := Config (Grid N) × (Grid N → ℝ)

def direction (u v : Grid N → ℝ) (r : ℝ) := u + r • v

theorem direction_deriv (u v : Grid N → ℝ) :
    HasDerivAt (direction u v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u

@[simp] theorem direction_zero (u v : Grid N → ℝ) : direction u v 0 = u := by simp [direction]

theorem along {F : (Grid N → ℝ) → ℝ} (hF : DifferentiableAt ℝ F y)
    {v : ℝ → Grid N → ℝ} (hv : HasDerivWithinAt v z (Set.Ici 0) 0) (he : v 0 = y)
    (hd : HasDerivAt (fun r => F (direction y z r)) R 0) :
    HasDerivWithinAt (fun t => F (v t)) R (Set.Ici 0) 0 := by
  subst y
  have h' : HasFDerivAt F (fderiv ℝ F (v 0)) (direction (v 0) z 0) := by
    rw [direction_zero]; exact hF.hasFDerivAt
  rw [hd.unique (h'.comp_hasDerivAt 0 (direction_deriv _ _))]
  exact hF.hasFDerivAt.comp_hasDerivWithinAt _ hv

structure Steady (K : Kac (Grid N)) (β θ Q δ : ℝ) (m : ℤ)
    (P : Measure (State N)) : Prop where
  marginal : ∀ F : Config (Grid N) → ℝ,
    (∫ w, F w.1 ∂P) = ∑ σ, K.gibbs β m σ*F σ
  sector : ∀ᵐ w ∂P, mag w.1 = m
  center : ∀ᵐ w ∂P, ∑ x, w.2 x = 0
  bound : ∃ A, ∀ᵐ w ∂P, ‖w.2‖ ≤ A
  generator : ∀ (F : (Grid N → ℝ) → Config (Grid N) → ℝ) (G : State N → ℝ),
    ContDiff ℝ 1 F → Measurable G →
    (∀ σ y, HasDerivAt (fun r => F (direction y (velocity K β θ Q δ σ y) r) σ)
      (G (σ,y)) 0) → (∫ w, G w + K.auxGenerator β Q (F w.2) w.1 ∂P) = 0

theorem steady (h : Chain (K.auxStationary β hQ m hm hp) μ X)
    (hy : Driven h Y (velocity K β θ Q δ)) (hc : ∀ w, ∑ x, Y 0 w x = 0) :
    Steady K β θ Q δ m (μ.map (fun w => (X 0 w,Y 0 w))) where
  marginal F := by
    erw [integral_map (hy.pair 0).aemeasurable
      ((measurable_of_countable F).comp measurable_fst).aestronglyMeasurable]
    exact h.marginal 0 F
  sector := by
    apply (ae_map_iff (hy.pair 0).aemeasurable (measurableSet_eq_fun
      ((measurable_of_countable mag).comp measurable_fst) measurable_const)).mpr
    exact (Kac.stationary_sector (k := K) (β := β) h (fun _ => rfl) hm hp).mono
      fun _ hw => (hw 0).1
  center := by
    apply (ae_map_iff (hy.pair 0).aemeasurable (measurableSet_eq_fun
      (Finset.measurable_sum _ (fun x _ => (measurable_pi_apply x).comp measurable_snd))
        measurable_const)).mpr
    exact ae_of_all _ hc
  bound := by
    obtain ⟨C,_,hb⟩ := hy.bounded
    exact ⟨C,(ae_map_iff (hy.pair 0).aemeasurable
      (measurableSet_le measurable_snd.norm measurable_const)).mpr (ae_of_all _ (hb 0))⟩
  generator F G hF hG hd := by
    have hj : Measurable (fun w : State N => K.auxGenerator β Q (F w.2) w.1) := by
      simp_rw [← K.auxSystem_L β hQ]
      exact Driven.test_meas ((K.auxSystem β hQ).L.continuous.comp hF.continuous)
    rw [integral_map (hy.pair 0).aemeasurable (hG.add hj).aestronglyMeasurable]
    simp only [← K.auxSystem_L β hQ]
    apply hy.generator hF
    filter_upwards [hy.right] with w hw
    exact along (((contDiff_pi.mp hF) (X 0 w)).differentiable one_ne_zero _)
      (hw 0) rfl (hd _ _)

theorem steady_exists (K : Kac (Grid N)) (β δ : ℝ) (hQ : 0 ≤ Q)
    (hm : |m| ≤ (Fintype.card (Grid N) : ℤ)) (hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2])
    (hk : K.TranslationInvariant) (hd : Stable K Q θ)
    (hs : |(m:ℝ)/Fintype.card (Grid N)| < 1) :
    ∃ P : Measure (State N), IsProbabilityMeasure P ∧ Steady K β θ Q δ m P := by
  obtain ⟨Ω,mΩ,μ,X,_,h⟩ := chain_exists (K.auxStationary β hQ m hm hp)
  have hy := driven h hk hd hs δ
  exact ⟨_,Measure.isProbabilityMeasure_map (hy.pair 0).aemeasurable,
    steady h hy (remainder_center _ _ _ _ _ _ _)⟩

end Kawasaki.Auxiliary
