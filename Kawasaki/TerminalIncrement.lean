import Kawasaki.MovingJump
import Kawasaki.AuxBracketTV
import Kawasaki.ObservationLp

/-! Pathwise variation of constants for a propagated linear observable.
No distributional approximation is involved. -/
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
open Chaos
variable {B D r a b q : ℝ} {u v : Grid N → ℝ} {p : ℕ}
    (h : Chain (K.auxStationary β hQ m hm hp) μ X)

theorem moving_project (hk : K.TranslationInvariant) (hs : |spinMean σ| < 1)
    (u : Grid N → ℝ) (T t : ℝ) {Y : ℝ → Grid N → ℝ}
    (hy : HasDerivWithinAt Y (velocity K β θ Q δ σ (Y t)) (Set.Ici t) t) :
    HasDerivWithinAt (fun s => project K δ (backward K Q θ u T s) (σ,Y s))
      (-K.auxGenerator β Q (spinLinear (terminalLoad K Q θ δ u T t)) σ) (Set.Ici t) t := by
  let v := backward K Q θ u T t
  let z := velocity K β θ Q δ σ (Y t)
  have hv := (backward_deriv hk Q θ u T t).hasDerivWithinAt (s := Set.Ici t)
  have hd (i : Grid N) (_ : i ∈ univ) : HasDerivWithinAt
      (fun s => backward K Q θ u T s i * noise K δ (σ,Y s) i)
      ((-relax K Q θ v i)*noise K δ (σ,Y t) i + v i * (-z i)) (Set.Ici t) t :=
    (hasDerivWithinAt_pi.mp hv i).mul ((hasDerivWithinAt_pi.mp hy i).const_sub (field K σ i/δ))
  have he := HasDerivWithinAt.fun_sum hd
  simp only [neg_mul,mul_neg,sum_add_distrib,sum_neg_distrib] at he
  have hd' := drift_cancellation K β θ Q δ hs v (Y t)
  change HasDerivWithinAt _ (-K.auxGenerator β Q (spinLinear (loading K δ v)) σ) _ _
  have heq : -K.auxGenerator β Q (spinLinear (loading K δ v)) σ =
      -project K δ (relax K Q θ v) (σ,Y t) + -evaluate v z := by
    unfold z; linarith
  rw [heq]; exact he

def terminalM (K : Kac (Grid N)) (β Q θ δ : ℝ) (X : ℝ → Ω → Config (Grid N))
    (u : Grid N → ℝ) (T s : ℝ) (w : Ω) :=
  project K δ (backward K Q θ u T (min s T)) (observed K β θ Q δ X (min s T) w)

def terminalMark (Ω : Type) (K : Kac (Grid N)) (Q θ δ : ℝ) (u : Grid N → ℝ) (T : ℝ) :
    Marked Ω (Grid N) := fun s _ => terminalLoad K Q θ δ u T (min s T)

omit mΩ in
theorem terminal_value (K : Kac (Grid N)) (β Q θ δ : ℝ) (X : ℝ → Ω → Config (Grid N))
    (u : Grid N → ℝ) (T : ℝ) (w : Ω) :
    terminalM K β Q θ δ X u T T w = evaluate u (noise K δ (observed K β θ Q δ X T w)) := by
  rw [terminalM,min_self,backward,sub_self,advance_zero _ _ _ (centerVec_sum u),project]
  exact eval_center _ (fluct_center _ _ _ (remainder_center _ _ _ _ _ _ _ _))

variable (k : Scale K β θ Q δ m c B)
include h k

theorem terminal_increments (u : Grid N → ℝ) (T : ℝ) :
    ∀ᵐ w ∂μ, ∀ a b, a ≤ b → b ≤ T →
      terminalM K β Q θ δ X u T b w - terminalM K β Q θ δ X u T a w =
        Kac.spinIntegral h (terminalMark Ω K Q θ δ u T) a b w := by
  let Y := remainder K β θ Q δ X
  have hy : Driven h Y (velocity K β θ Q δ) :=
    driven h k.invariant k.stable (k.sector.trans_lt (by norm_num)) δ
  filter_upwards [hy.right,Kac.stationary_sector (k := K) (β := β) h (fun _ => rfl) hm hp]
    with w hw he
  let F (σ : Config (Grid N)) (t : ℝ) := project K δ (backward K Q θ u T t) (σ,Y t w)
  let G (σ : Config (Grid N)) (t : ℝ) := K.auxGenerator β Q (spinLinear (terminalLoad K Q θ δ u T t)) σ
  have hF σ : Continuous (F σ) := by
    have hv := backward_cont k.invariant Q θ u T
    have hd : Continuous (fun t => noise K δ (σ,Y t w)) :=
      (noise_cont _ _).comp (continuous_const.prodMk (hy.continuous w))
    exact continuous_finset_sum _ fun x _ => ((continuous_apply x).comp hv).mul
      ((continuous_apply x).comp hd)
  have hG σ : Continuous (G σ) := by
    have hl := load_cont k.invariant Q θ δ u T
    unfold G Kac.auxGenerator spinLinear
    fun_prop
  have hd t : HasDerivWithinAt (F (X t w)) (-G (X t w) t) (Set.Ici t) t :=
    moving_project k.invariant ((k.spin (he t).1).trans_lt (by norm_num)) u T t (hw t)
  intro a b hab hb
  have hI := ((h.regular w).moving_ito hF hG hd hab).2
  rw [intervalIntegral.integral_of_le hab] at hI
  rw [terminalM,terminalM,min_eq_left hb,min_eq_left (hab.trans hb)]
  apply hI.trans
  apply congrArg₂ (· - ·)
  · apply sum_congr rfl
    intro t ht
    have ht' := ((h.regular w).mem_jumps.mp ht).1.2.trans hb
    have hu : ∑ x, backward K Q θ u T t x = 0 := advance_center _ _ _ _ _
    simp only [F,project_eq K δ hu,terminalMark,min_eq_left ht',sub_sub_sub_cancel_right]
    rfl
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [terminalMark,min_eq_left (ht.2.trans hb),K.auxSystem_L]
  rfl

end Kawasaki.Auxiliary
