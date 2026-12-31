import Kawasaki.ObservationLp

/-! l:noise in the stable regime, uniformly over all real times. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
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

theorem stable_noise {s q : ℝ} (hs : 0 < s) (hq : 1 ≤ q) :
    ∃ C, 0 < C ∧ ∀ᶠ n in atTop, ∀ t : ℝ,
      lpNorm (fun w => gn ρ (-s) (noise (K n) (amplitude d b (mesh (size n)))
        (observed (K n) (β n) (β n) (fluctScale d b (mesh (size n)))
          (amplitude d b (mesh (size n))) (X n) t w))) (ENNReal.ofReal q) (μ n) ≤ C := by
  let Q n := fluctScale d b (mesh (size n))
  let δ n := amplitude d b (mesh (size n))
  let Y n := remainder (K n) (β n) (β n) (Q n) (δ n) (X n)
  let Z n w := noise (K n) (δ n) (X n 0 w,Y n 0 w)
  let G n := (fun z => gn ρ (-s) z) ∘ noise (K n) (δ n)
  have hcG n : Continuous (G n) := (gn_cont _ _ _).comp (noise_cont _ _)
  have hβ := stable_parameters (mesh_tendsto.comp hn) (fun _ => mesh_pos _) ha hb' ht
  obtain ⟨c,B,hc,hB,hscale⟩ := h.auxiliary_scale hf hn ha hg hd (by linarith) hb' hk ht hA hm hβ
  have hy : GridMom atTop μ ρ (-s) (fun n => Y n 0) := by
    apply GridMom.of_sup H hs.le hn
    intro p hp'
    have h₀ := h.gaussrem hf hn ha hg hd H hb hb' hk ht hA hm hx
      (r := 0) (q := ↑p) (by linarith) (by linarith) (by exact_mod_cast hp')
    refine ⟨4^p,by positivity,?_⟩
    filter_upwards [hscale,h₀] with n k he
    have hu := he 0
    rw [ENNReal.ofReal_natCast,rpow_zero,mul_one] at hu
    have hl := max_lp_all (hx n) k 0
    have hi := hl.norm_rpow (Nat.cast_nonneg p)
    simp only [rpow_natCast] at hi
    have hy' := driven (hx n) k.invariant k.stable (k.sector.trans_lt (by norm_num)) (δ n)
    obtain ⟨L,_,hmx⟩ := hy'.bounded
    have hr : RegularOn (fun t w => ‖Y n t w‖) 0 (0+1) :=
      ⟨fun w _ _ => (hy'.continuous w).norm.continuousWithinAt,fun w =>
        ⟨L,fun t _ => by rw [abs_norm]; exact hmx _ _⟩⟩
    refine ⟨_,hi,ae_of_all _ fun w => pow_le_pow_left₀ (abs_nonneg _) ?_ p,?_⟩
    · rw [Real.norm_eq_abs]
      exact (hr.le_peak (show (0:ℝ) ∈ Set.Icc 0 (0+1) by simp) w).trans (le_abs_self _)
    rw [← hl.power_norm hp']
    exact pow_le_pow_left₀ lpNorm_nonneg hu p
  have hX : GridMom atTop μ ρ (-s) (fun n w => (K n).gridX d b (X n 0 w)) := by
    apply GridMom.of_ext H
    intro p _
    obtain ⟨C,hC,he⟩ := h.stable_moments hf H hn ha hg hd hb hb' hk ht hA hm
      (Eventually.of_forall fun n => (K n).gibbs_sum _ _ (hv n) (hp n)) s hs p
    refine ⟨C,hC,?_⟩
    filter_upwards [he] with n he'
    let U := fun σ => ‖extendField H (-s) ((K n).gridX d b σ)‖^p
    simp only [abs_norm]
    exact Upper.of_integral ((hx n).integrable_eval 0 U) (((hx n).marginal 0 U).trans_le he')
  have hM := (GridMom.one (P := μ) (l := atTop) (N := size) H (-s)).scale
    (Moments.bound (hm.abs.eventually (ge_mem_nhds (lt_add_one |M|))))
  have hz : GridMom atTop μ ρ (-s) Z := by
    apply ((hX.sub hM).sub hy).congr
    refine Eventually.of_forall fun n => ?_
    filter_upwards [Kac.stationary_sector (k := K n) (β := β n) (hx n)
      (fun _ => rfl) (hv n) (hp n)] with w hw
    funext x
    simp only [Z,noise,fluct,field,Kac.gridX,Kac.rescaled,spinMean,(hw 0).1,sectorMass,
      Pi.sub_apply,Pi.one_apply,δ,div_mul_eq_div_div,sub_div,mul_one]
  obtain ⟨C,hC,he⟩ := Moments.lp hz (zero_lt_one.trans_le hq)
    (hscale.mono fun n k => observed_all (hx n) k (hcG n))
  refine ⟨C,hC,?_⟩
  filter_upwards [hscale,he] with n k hu t
  exact ((observed_lp (hx n) k (hcG n) t _).trans
    (observed_lp (hx n) k (hcG n) 0 _).symm).trans_le hu

end Kawasaki.RadialProfile
