import Kawasaki.CriticalTests

/-! §5 temperature, maximum field and current estimates from the physical assumptions. -/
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

theorem RadialProfile.local_inputs :
    1/2 ≤ b ∧ b < 1 ∧ ThermalTemperature size β g b ∧ FieldMoments size K β m g b := by
  obtain ⟨ρ,H⟩ := smooth_cutoff_exists
  obtain ⟨hu,_⟩ := h.mom hf H hn ha hd hg hv hp hm hk ht
  have hx : extendedMoments H size K β m (fun n => (K n).gridX d b) := by
    intro s hs j
    by_cases hj : j = 0
    · exact ⟨1,zero_lt_one,Eventually.of_forall fun n => by
        simpa only [hj,pow_zero,mul_one] using (K n).gibbs_sum_le (β n) (m n)⟩
    obtain ⟨C,hC,h'⟩ := hu s hs j (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj))
    exact ⟨C,hC,Eventually.of_forall fun n => by simpa only [rpow_natCast] using h' n⟩
  have hW := hx.maximum hg hd
  rcases ht with ⟨rfl,hβ⟩|⟨hb,hb',_,hβ⟩
  · obtain ⟨_,_,he⟩ := h.kaclog hf hn hg hd (by norm_num : (0:ℝ) < 1/2) (by norm_num) hk
    exact ⟨le_rfl,by norm_num,critical_thermal hn hg he hβ,hW⟩
  refine ⟨hb.le,hb',stable_thermal hn hg ha hb.le hb' (A := A) ?_,hW⟩
  have hl := (hβ.tendsto_div_nhds_zero.div_const 2).const_add A
  rw [zero_div,add_zero] at hl
  apply hl.congr'
  filter_upwards with n
  dsimp only [tempScale]
  have := accel_positive ha b (size n)
  have := mesh_pos (size n)
  field_simp
  ring

theorem RadialProfile.current (i : Fin 2) : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
    ∀ full : Bool, ∀ φ : Grid (size n) → ℝ, (∀ x, |φ x| ≤ 1) →
    (K n).resNorm (β n) (m n) (bonds (axes (size n))) (accel a b (mesh (size n)))
      (scaledCurrentError (K n) (β n) (axes (size n) i) a d b full φ) < η := by
  obtain ⟨P,hP,hP'⟩ := annulus_exists
  obtain ⟨hb,hb',hβ,hw⟩ := h.local_inputs hf hn ha hd hg hv hp hm hk ht
  exact sampled_current h hf hP hP' hn ha hd hg hb hb' hk hβ hw i

end Kawasaki

