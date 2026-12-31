import Kawasaki.GaussRem
import Kawasaki.NoiseWindowBound

/-! Uniform unit-window estimate including each finite lattice where the auxiliary semigroup is stable. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β θ : ℕ → ℝ} {a b d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}
    {ρ : Plane → ℝ}
    (H : Cutoff ρ) (hb : 1/2 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) (hA : A < 4*π^2*(moment2 F / (4*a*g^2)))
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hx : ∀ n, Chain ((K n).auxStationary (β n) (fluct_pos hd b (size n)).le
      (m n) (hv n) (hp n)) (μ n) (X n))
include h hf hn ha hg hd H hb hb' hk ht hA hm hx



theorem gaussrem_uniform {r q : ℝ} (h₁ : r < 4*b-2) (h₂ : r < b) (hq : 1 ≤ q) :
    let valid n := Stable (K n) (fluctScale d b (mesh (size n))) (β n)
    let U n := maxRemainder (K n) (β n) (fluctScale d b (mesh (size n)))
        (amplitude d b (mesh (size n))) (X n)
    (∀ᶠ n in atTop, valid n) ∧ ∃ L, 0 < L ∧ ∀ n, valid n → ∀ u,
      AllLp (μ n) (U n u) ∧ lpNorm (U n u) (ENNReal.ofReal q) (μ n) ≤ L * mesh (size n)^r := by
  intro valid U
  have hβ := stable_parameters (mesh_tendsto.comp hn) (fun _ => mesh_pos _) ha hb' ht
  obtain ⟨_,_,_,_,hk'⟩ := h.auxiliary_scale hf hn ha hg hd (by linarith) hb' hk ht hA hm hβ
  refine ⟨hk'.mono fun _ z => z.stable,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.gaussrem hf hn ha hg hd H hb hb' hk ht hA hm hx h₁ h₂ hq)
  have early (n) : ∃ L, valid n → ∀ u, AllLp (μ n) (U n u) ∧
      lpNorm (U n u) (ENNReal.ofReal q) (μ n) ≤ L * mesh (size n)^r := by
    by_cases hv : valid n
    case neg => exact ⟨0,fun h => (hv h).elim⟩
    let Q := fluctScale d b (mesh (size n))
    let δ := amplitude d b (mesh (size n))
    let Y := remainder (K n) (β n) (β n) Q δ (X n)
    have hy := (hx n).driven hv.positive (Auxiliary.component (K n) (β n) (β n) Q δ)
    obtain ⟨C,hC,hc⟩ := hy.bounded
    let B := ‖synthesize (size n)‖*C
    have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) hC
    have hu (t w) : |‖Y t w‖| ≤ B := by
      rw [abs_norm]
      exact ((synthesize (size n)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hc t w) (norm_nonneg _))
    refine ⟨B / mesh (size n)^r,fun _ u => ?_⟩
    have hi : u ≤ u+1 := by linarith
    have hr : RegularOn (fun t w => ‖Y t w‖) u (u+1) :=
      ⟨fun w _ _ => ((synthesize (size n)).continuous.comp (hy.continuous w)).norm.continuousWithinAt,
        fun w => ⟨_,fun t _ => hu t w⟩⟩
    have hm : Measurable (U n u) :=
      hr.measurable hi fun t _ => ((observed_stationary (hx n) (β n) δ t).1.snd).norm
    have hl (w) : ‖U n u w‖ ≤ B := by
      change ‖peak (fun t w => ‖Y t w‖) u (u+1) w‖ ≤ B
      rw [Real.norm_of_nonneg (hr.nonneg hi w)]
      exact peak_le hi fun t _ => hu t w
    have he : AllLp (μ n) (U n u) :=
      fun _ _ => MemLp.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hl)
    have := mesh_pos (size n)
    rw [div_mul_cancel₀ _ (by positivity : mesh (size n)^r ≠ 0)]
    refine ⟨he,lower_lp he hB (zero_lt_one.trans_le hq) (Nat.le_ceil q) ?_⟩
    apply le_trans (integral_mono ((he.norm_rpow (Nat.cast_nonneg ⌈q⌉₊)).congr
      (ae_of_all _ fun w => Real.rpow_natCast _ _)) (integrable_const (B^⌈q⌉₊))
        fun w => pow_le_pow_left₀ (norm_nonneg _) (hl w) _)
    simp
  choose L hl using early
  obtain ⟨C,hC⟩ := ((Set.finite_Iio N).image L).bddAbove
  refine ⟨max C 4,by positivity,fun n hn t => ⟨(hl n hn t).1,?_⟩⟩
  have := mesh_pos (size n)
  rcases lt_or_ge n N with he|he
  · exact (hl n hn t).2.trans (mul_le_mul_of_nonneg_right
      ((hC (Set.mem_image_of_mem L he)).trans (le_max_left _ _)) (by positivity))
  exact (hN n he t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Kawasaki.RadialProfile

