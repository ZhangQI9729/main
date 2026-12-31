import Kawasaki.PairFence

/-! §4. The rough critical estimate for the response, the
linear noise and the original smoothed spin field. -/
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
variable {B D r : ℝ}

theorem zero_mean_norm (hz : ∑ x, y x = 0) (hC : 0 ≤ C) (h : ∀ i j, y i-y j ≤ C) :
    ‖y‖ ≤ C := by
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  have hu := sum_le_sum (s := univ) fun j _ => h i j
  have hl := sum_le_sum (s := univ) fun j _ => h j i
  simp only [sum_sub_distrib,hz,sub_zero,zero_sub,sum_const,card_univ,nsmul_eq_mul] at hu hl
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_of_mul_le_mul_left (by rw [mul_neg]; linarith) hn,le_of_mul_le_mul_left hu hn⟩

def rough (K : Kac (Grid N)) (δ : ℝ) (w : State N) :=
  1 + ‖w.2‖ + ‖noise K δ w‖ + ‖K.rescaled δ w.1‖

theorem rough_one (K : Kac (Grid N)) (δ : ℝ) (w : State N) : 1 ≤ rough K δ w := by
  unfold rough
  linarith [norm_nonneg w.2,norm_nonneg (noise K δ w),norm_nonneg (K.rescaled δ w.1)]

theorem cont_rough (K : Kac (Grid N)) (δ : ℝ) : Continuous (rough K δ) :=
  (((continuous_const.add continuous_snd.norm).add (noise_cont K δ).norm).add
    ((continuous_of_discreteTopology (f := K.rescaled δ)).comp continuous_fst).norm)

theorem rescale_bound (h : Scale K β θ Q δ m c B) (hm : mag σ = m)
    (y : Grid N → ℝ) : ‖K.rescaled δ σ‖ ≤ ‖y‖ + B + ‖fluct K δ σ y‖ := by
  have hB := h.hB
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [decomposition K δ σ y,norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [add_assoc]
  apply add_le_add (by rw [← norm_eq_abs]; exact norm_le_pi_norm y i)
  rw [spinMean,hm]
  exact (abs_add_le _ _).trans (add_le_add h.mass (by
    rw [← norm_eq_abs]; exact norm_le_pi_norm _ _))

def roughFactor (D r B : ℝ) := 1 + 2*threshold D r B + 512/D + B

theorem roughFactor_pos (hD : 0 < D) (hB : 0 < B) (r : ℝ) : 0 < roughFactor D r B := by
  have := zero_lt_one.trans_le (threshold_bounds hD hB r).1
  unfold roughFactor; positivity

theorem Critical.rough_bound (a : Critical K β Q δ m c B D r C)
    (h : Chain (K.auxStationary β hQ m hm hp) μ X) :
    ∀ᵐ w ∂μ, rough K δ (X 0 w,remainder K β 1 Q δ X 0 w) ≤
      roughFactor D r B * width N + 34 * maxNoise K β 1 Q δ X (-1) w := by
  let Y := remainder K β 1 Q δ X
  have hy : Driven h Y (velocity K β 1 Q δ) := driven h a.invariant a.stable
    (by linarith [a.sector]) δ
  have hreg := magnitude_regular hy (-1) (-1+1)
  filter_upwards [hy.right,Kac.stationary_sector (k := K) (β := β) h (fun _ => rfl) hm hp]
    with w hw hs
  let U := maxNoise K β 1 Q δ X (-1) w
  have hU : 0 ≤ U := hreg.nonneg (by norm_num) w
  have hZ (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 0) : ‖fluct K δ (X t w) (Y t w)‖ ≤ U :=
    (le_abs_self _).trans (hreg.le_peak (by simpa using ht) w)
  let L := threshold D r B*width N + 16*U
  have hL : 1 ≤ L := (one_le_mul_of_one_le_of_one_le
    (threshold_bounds a.hD a.hB r).1 (width_one N)).trans
    (le_add_of_nonneg_right (by positivity))
  have hb := barrier a.hD hL (hy.continuous w) hw (by
    intro t ht b hb he i j hij
    apply a.contact (hs t).1 _ _ he hij
    · exact (le_add_of_nonneg_right (by positivity : 0 ≤ 16*U)).trans hb
    · unfold L at hb
      linarith [hZ t ht,mul_nonneg (zero_le_one.trans (threshold_bounds a.hD a.hB r).1)
        (zero_le_one.trans (width_one N))])
  have hn : ‖Y 0 w‖ ≤ L + 256/D :=
    zero_mean_norm (remainder_center K β 1 Q δ X 0 w) (by
      have := a.hD; have := zero_lt_one.trans_le hL; positivity) hb
  change 1+‖Y 0 w‖+‖fluct K δ (X 0 w) (Y 0 w)‖+‖K.rescaled δ (X 0 w)‖ ≤
    roughFactor D r B * width N + 34*U
  have hv := le_mul_of_one_le_right (show 0 ≤ 1+512/D+B by
    have := a.hB; have := a.hD; positivity) (width_one N)
  unfold roughFactor
  unfold L at hn
  linarith [show 512/D = 2*(256/D) by ring,hZ 0 (by simp),rescale_bound a.toScale (hs 0).1 (Y 0 w)]

end Kawasaki.Auxiliary
