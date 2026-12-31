import Kawasaki.TerminalMartingale
import Kawasaki.CriticalNoise

/-! l:auxbracket directly in the parameters of the sampled model. -/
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
include h hf hn ha hg hd hm hk hβ hx

theorem auxbracket {ρ : Plane → ℝ} (H : Cutoff ρ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ L, 0 < L ∧ ∀ᶠ n in atTop, ∀ (T : ℝ) (x : Grid (size n)) (u : Grid (size n) → ℝ),
      (u = pointRow x ∨ ∃ J : ℝ, 1 ≤ J ∧ u = cutRow ρ J x) →
      let Q := fluctScale d (1/2) (mesh (size n))
      let δ := amplitude d (1/2) (mesh (size n))
      let Z := terminalM (K n) (β n) Q 1 δ (X n) u T
      let V t w := terminalBracket (K n) (β n) Q 1 δ (X n) u T w t
      Martingale Z (hx n).past (μ n) ∧
      Martingale (fun t w => Z t w ^ 2 - V t w) (hx n).past (μ n) ∧
      (∀ a, Pred (hx n).past a V) ∧
      (∀ w, Z T w = Chaos.evaluate u (criticalZ (K n) (β n) d (X n) T w)) ∧
      lpNorm (bracketTV (K n) (β n) Q 1 δ (X n) u T) (ENNReal.ofReal q) (μ n) ≤
        L * δ * width (size n)^7 := by
  obtain ⟨c,B,hc,hB,hs⟩ := h.critical_scale hf hn ha hg hd hm hk hβ
  let C := tvCost H (d^4) (2*a*d^2*A) B c q
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [hs] with n k T x u hu
  obtain ⟨hZ,_,hA,hP,_⟩ := terminal_martingale (hx n) k.toScale u T
  exact ⟨hZ,hA,hP,terminal_value _ _ _ _ _ _ _ _,
    (Auxiliary.auxbracket (hx n) k H hq x hu T).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) k.hd.le)
        (pow_nonneg (zero_le_one.trans (width_one _)) _))⟩

theorem bracket_vanish {ρ : Plane → ℝ} (H : Cutoff ρ) {q : ℝ} (hq : 1 ≤ q)
    (T : ℕ → ℝ) (x : ∀ n, Grid (size n)) (u : ∀ n, Grid (size n) → ℝ)
    (hu : ∀ n, u n = pointRow (x n) ∨ ∃ J : ℝ, 1 ≤ J ∧ u n = cutRow ρ J (x n)) :
    Tendsto (fun n => lpNorm (bracketTV (K n) (β n) (fluctScale d (1/2) (mesh (size n)))
      1 (amplitude d (1/2) (mesh (size n))) (X n) (u n) (T n)) (ENNReal.ofReal q) (μ n))
      atTop (𝓝 0) := by
  obtain ⟨L,_,he⟩ := h.auxbracket hf hn ha hg hd hm hk hβ hx H hq
  have hv := (scaled_log hn (by norm_num : (0:ℝ) < 1/2) d 7).const_mul L
  rw [mul_zero] at hv
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ hv
  filter_upwards [he] with n hn'
  rw [← mul_assoc]
  exact (hn' (T n) (x n) (u n) (hu n)).2.2.2.2

end Kawasaki.RadialProfile

