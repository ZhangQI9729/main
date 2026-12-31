import Kawasaki.TerminalRow
import Kawasaki.TVPrimitive

/-! The exact compensator on a half-line and its deterministic comparison.
The density uses the right state, equivalent in time integral to the left limit. -/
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

def terminalLoad (K : Kac (Grid N)) (Q θ δ : ℝ) (u : Grid N → ℝ) (T t : ℝ) :=
  loading K δ (backward K Q θ u T t)

def prediction (K : Kac (Grid N)) (Q θ : ℝ) (u : Grid N → ℝ) (T : ℝ) :=
  cumul T (fun t => 2*energy (K.apply (backward K Q θ u T t)))

def bracketRate (K : Kac (Grid N)) (β Q θ δ : ℝ) (X : ℝ → Ω → Config (Grid N))
    (u : Grid N → ℝ) (T : ℝ) (w : Ω) (t : ℝ) :=
  K.auxBracket β Q (X t w) (terminalLoad K Q θ δ u T t)

def terminalBracket (K : Kac (Grid N)) (β Q θ δ : ℝ) (X : ℝ → Ω → Config (Grid N))
    (u : Grid N → ℝ) (T : ℝ) (w : Ω) :=
  cumul T (bracketRate K β Q θ δ X u T w)

def bracketTV (K : Kac (Grid N)) (β Q θ δ : ℝ) (X : ℝ → Ω → Config (Grid N))
    (u : Grid N → ℝ) (T : ℝ) (w : Ω) :=
  (eVariationOn (terminalBracket K β Q θ δ X u T w - prediction K Q θ u T) (Set.Iic T)).toReal

theorem prediction_end (hk : K.TranslationInvariant) (ha : Stable K Q θ)
    (u : Grid N → ℝ) (T : ℝ) : prediction K Q θ u T T = covariance K Q θ u := by
  rw [prediction,cumul,min_self]
  exact (backward_variance hk ha _ _).2

theorem load_cont (hk : K.TranslationInvariant) (Q θ δ : ℝ) (u : Grid N → ℝ) (T : ℝ) :
    Continuous (terminalLoad K Q θ δ u T) := by
  have hc := backward_cont hk Q θ u T
  unfold terminalLoad loading Kac.apply
  fun_prop

theorem bracket_pos (K : Kac (Grid N)) (β : ℝ) (hQ : 0 ≤ Q) (σ : Config (Grid N))
    (v : Grid N → ℝ) : 0 ≤ K.auxBracket β Q σ v :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (K.auxRate_nonneg _ _ _ _) (sq_nonneg _))

theorem all_brackets (k : Scale K β θ Q δ m c B) :
    ∃ L, ∀ σ : Config (Grid N), ∀ u, K.auxBracket β Q σ (loading K δ u) ≤
      L * (2*energy (K.apply u)) := by
  let r (p : Config (Grid N) × Grid N × Grid N) := K.auxRate β p.1 p.2.1 p.2.2
  obtain ⟨M,hM⟩ := (Set.finite_range r).bddAbove
  refine ⟨4*M*Fintype.card (Grid N),fun σ v => ?_⟩
  have hu : 0 ≤ M := (K.auxRate_nonneg β σ 0 0).trans (hM (Set.mem_range_self (σ,0,0)))
  let w := loading K δ v
  have he := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) fun y _ =>
    mul_le_mul_of_nonneg_right (show K.auxRate β σ x y ≤ M from
      hM (Set.mem_range_self (σ,x,y))) (sq_nonneg (w x-w y)))
  simp only [← mul_sum,pair_sq w] at he
  apply (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) k.hQ.le)).trans
  rw [← energy_loading K k.hd k.hq]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (center_sq_le w) (by positivity)) hu)
    (mul_nonneg (by norm_num) k.hQ.le))
  unfold w
  exact le_of_eq (by ring)

include h
omit [IsProbabilityMeasure μ] in
theorem bracket_joint (hk : K.TranslationInvariant) (θ δ : ℝ) (u : Grid N → ℝ) (T : ℝ) :
    Measurable (Function.uncurry (bracketRate K β Q θ δ X u T)) := by
  have hl : Measurable (fun z : Ω × ℝ => terminalLoad K Q θ δ u T z.2) :=
    (load_cont hk Q θ δ u T).measurable.comp measurable_snd
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun x _ =>
    Finset.measurable_fun_sum _ fun y _ => ?_)
  exact (h.joint (fun σ => K.auxRate β σ x y)).mul
    ((((measurable_pi_apply x).comp hl).sub ((measurable_pi_apply y).comp hl)).pow_const _)

variable (k : Scale K β θ Q δ m c B)
include k
omit [IsProbabilityMeasure μ] in
theorem bracket_integrable (u : Grid N → ℝ) (T : ℝ) (w : Ω) :
    IntegrableOn (bracketRate K β Q θ δ X u T w) (Set.Iic T) := by
  obtain ⟨L,hl⟩ := all_brackets k
  refine ((backward_variance k.invariant k.stable u T).1.const_mul L).mono'
    (bracket_joint h k.invariant θ δ u T).of_uncurry_left.aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by
    rw [Real.norm_of_nonneg (show 0 ≤ bracketRate _ _ _ _ _ _ _ _ _ t from
      bracket_pos K β hQ (X t w) (terminalLoad K Q θ δ u T t))]
    exact hl _ _

omit [IsProbabilityMeasure μ] in
theorem bracket_measurable (u : Grid N → ℝ) (T t : ℝ) :
    Measurable (fun w => terminalBracket K β Q θ δ X u T w t) :=
  (bracket_joint h k.invariant θ δ u T).stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure μ] in
theorem bracketTV_measurable (u : Grid N → ℝ) (T : ℝ) :
    Measurable (bracketTV K β Q θ δ X u T) :=
  tv_measurable (F := fun w => terminalBracket K β Q θ δ X u T w - prediction K Q θ u T)
    (fun w => (cumul_cont (bracket_integrable h k u T w)).sub
      (cumul_cont (backward_variance k.invariant k.stable u T).1))
    (fun t => (bracket_measurable h k u T t).sub measurable_const) T

end Kawasaki.Auxiliary
