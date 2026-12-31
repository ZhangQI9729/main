import Kawasaki.NoiseWindowBound

/-! l:supZ for the exact scaling and every starting time. A single logarithm suffices. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a b d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A)
    (hx : ∀ n, Chain ((K n).auxStationary (β n) (fluct_pos hd b (size n)).le
      (m n) (hv n) (hp n)) (μ n) (X n))
include h hf hn ha hg hd hm hk ht

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem sampled_auxiliary :
    ∃ c B, 0 < c ∧ 1 ≤ B ∧ ∀ᶠ n in atTop,
      Scale (K n) (β n) (if b = 1/2 then 1 else β n) (fluctScale d b (mesh (size n)))
        (amplitude d b (mesh (size n))) (m n) c B := by
  rcases ht with ⟨rfl,hβ⟩|⟨hb,hb',hA,hβ⟩
  · obtain ⟨c,B,hc,hB,hs⟩ := h.critical_scale hf hn ha hg hd hm hk hβ
    simp only [if_true]
    exact ⟨c,B,hc,hB,hs.mono (fun _ h => h.toScale)⟩
  have he : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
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
  simp only [if_neg hb.ne']
  exact h.auxiliary_scale hf hn ha hg hd (by linarith) hb' hk he hA hm
    (stable_parameters (mesh_tendsto.comp hn) (fun _ => mesh_pos _) ha hb' he)

include hx in
theorem supZ {p : ℝ} (hp' : 1 ≤ p) :
    let θ n := if b = 1/2 then 1 else β n
    let good n := Stable (K n) (fluctScale d b (mesh (size n))) (θ n)
    let U n := maxNoise (K n) (β n) (θ n) (fluctScale d b (mesh (size n)))
      (amplitude d b (mesh (size n))) (X n)
    (∀ᶠ n in atTop, good n) ∧ ∃ L, 0 < L ∧ ∀ n, good n → ∀ u, AllLp (μ n) (U n u) ∧
      lpNorm (U n u) (ENNReal.ofReal p) (μ n) ≤ L * width (size n) := by
  intro θ good U
  obtain ⟨c,B,_,hB,hs⟩ := h.sampled_auxiliary hf hn ha hg hd hm hk ht
  refine ⟨hs.mono fun _ z => z.stable,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  have early (n) : ∃ L, 0 ≤ L ∧ (good n → ∀ u, AllLp (μ n) (U n u) ∧
      lpNorm (U n u) (ENNReal.ofReal p) (μ n) ≤ L) := by
    by_cases hv : good n
    · obtain ⟨A,hA,hu⟩ := window_bound (hx n) hv (amplitude d b (mesh (size n)))
      exact ⟨A,hA,fun _ u => ⟨(hu u).1,(hu u).2 p hp'⟩⟩
    exact ⟨0,le_rfl,fun h => (hv h).elim⟩
  choose L hL hu using early
  obtain ⟨C,hC⟩ := ((Set.finite_Iio N).image L).bddAbove
  have hB' := zero_le_one.trans hB
  let R := widthConstant B ⌈p⌉₊
  have hR : 0 < R := widthConstant_pos hB' _
  refine ⟨max C R,hR.trans_le (le_max_right _ _),fun n hv u => ⟨(hu n hv u).1,?_⟩⟩
  rcases lt_or_ge n N with hi|hi
  · exact (hu n hv u).2.trans ((hC (Set.mem_image_of_mem L hi)).trans
      ((le_max_left C R).trans (le_mul_of_one_le_right (hR.le.trans (le_max_right _ _))
        (width_one _))))
  have k := hN n hi
  exact (Auxiliary.supZ (hx n) k.sector k.temp k.hd k.hq k.invariant k.stable k.symbol_small
    hB' k.trace k.linear k.unit u hp').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (width_one _)))

end Kawasaki.RadialProfile

