import Kawasaki.PhysicalEstimates

/-! §6, l:drift-expansion and p:renormalized-drift with the physical counterterm. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
open Kac
variable {F P ρ : Plane → ℝ} {g b a d R A M ζ : ℝ}
  {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
  (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
  (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
  (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
  (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
  (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
  (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A)
include h hf hn ha hd hg hv hp hm hk ht

theorem RadialProfile.expansion (s : Finset Frequency) (z : Spectrum) :
    Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n))) (driftError (K n) (β n) (contactValue (K n)) a d b
        (gridPoly (size n) s z))) atTop (𝓝 0) := by
  obtain ⟨P,hP,hp'⟩ := annulus_exists
  obtain ⟨hb,hb',hβ,hw⟩ := h.local_inputs hf hn ha hd hg hv hp hm hk ht
  obtain ⟨ζ,hz,hz',_⟩ := loss_choice hb
  obtain ⟨_,_,_,_,_,hu⟩ := sampled_lattice h hf hP hp' hn ha hd hg hb hb' hz hz' hk hβ hw
  exact hu.expansion s z

theorem RadialProfile.drift (s : Finset Frequency) (z : Spectrum) :
    Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n)))
      (renormalizedError (K n) (β n) a d b ((K n).counterterm d b)
        (moment2 F / (4*a*g^2)) A (coupling a d b) s z)) atTop (𝓝 0) := by
  obtain ⟨P,hP,hp'⟩ := annulus_exists
  obtain ⟨ρ,H⟩ := smooth_cutoff_exists
  rcases ht with ⟨rfl,hβ⟩|⟨hb,hb',hA,hβ⟩
  · obtain ⟨hX,hw⟩ := h.critical_preparation hf H hn ha hd hg hm hk hβ hv hp
    simpa only [coupling,if_true] using
      sampled_critical_drift h hf hP hp' hn ha hd hg hk hβ hX (hw 3 le_rfl).1 s z
  have ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A) := by
    have hl := (hβ.tendsto_div_nhds_zero.div_const 2).const_add A
    rw [zero_div,add_zero] at hl
    apply hl.congr'
    filter_upwards with n
    dsimp only [tempScale]
    have := accel_positive ha b (size n)
    have := mesh_pos (size n)
    field_simp
    ring
  have hX := h.stable_moments hf H hn ha hg hd hb hb' hk ht hA hm
    (Eventually.of_forall fun n => (K n).gibbs_sum _ _ (hv n) (hp n))
  apply (sampled_stable_drift h hf hP hp' hn ha hd hg hb hb' hk ht hX s z).congr'
  filter_upwards with n
  unfold renormalizedError
  congr 2
  funext σ
  simp only [Pi.sub_apply,limitingDrift,coupling,if_neg hb.ne',zero_mul]

end Kawasaki

