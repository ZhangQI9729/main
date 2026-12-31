import Kawasaki.PastControl

/-! The square identity in (bq) for Υ on the negative half-line, with its exact constant. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}

abbrev JumpDomain (N : ℕ) := (Grid N × Grid N) × ℝ

def upsilon (N : ℕ) (Q T : ℝ) : Measure (JumpDomain N) :=
  pastControl (Grid N × Grid N) T (Kac.auxControl (Grid N) Q)

instance : SigmaFinite (upsilon N Q T) := by unfold upsilon; infer_instance

def siteJump (K : Kac (Grid N)) (Q θ δ : ℝ) (u : Grid N → ℝ) (T : ℝ)
    (d : JumpDomain N) : ℝ := rowMark Unit K Q θ δ u T d.2 () d.1

theorem site_jump_measurable (hk : K.TranslationInvariant) (Q θ δ : ℝ)
    (u : Grid N → ℝ) (T : ℝ) : Measurable (siteJump K Q θ δ u T) := by
  apply measurable_from_prod_countable_right
  intro i
  have hc := (load_cont hk Q θ δ u T).comp (continuous_id.min (continuous_const (y := T)))
  exact (continuous_const.mul (((continuous_apply i.2).comp hc).sub
    ((continuous_apply i.1).comp hc))).measurable

theorem site_jump_add (K : Kac (Grid N)) (Q θ δ : ℝ)
    (u v : Grid N → ℝ) (T : ℝ) : siteJump K Q θ δ (u+v) T =
    siteJump K Q θ δ u T + siteJump K Q θ δ v T := by
  have hc : centerVec (u+v) = centerVec u + centerVec v := by
    ext x
    simp only [centerVec,Pi.add_apply,sum_add_distrib,add_div]
    ring
  have hz (y z : Grid N → ℝ) (s : ℝ) : advance K Q θ (y+z) s =
      advance K Q θ y s + advance K Q θ z s := by
    rw [advance,advance,advance,← map_add]
    congr 1
    ext j
    have hhat (i : Frequency) : hat (y+z) i = hat y i + hat z i := hat_add _ _ _
    simp only [Pi.add_apply,expandGrid,hhat,Complex.add_re,Complex.add_im]
    split <;> ring
  ext d
  simp only [Pi.add_apply,siteJump,rowMark,spinMark,terminalMark,terminalLoad,backward,hc,hz,
    loading,Kac.apply,mul_add,sum_add_distrib,add_div]
  ring

variable (k : Scale K β θ Q δ m c B)
include k

theorem Scale.jump_square_density (u : Grid N → ℝ) (ht : t ≤ T) :
    Kac.auxControl (Grid N) Q * ∑ i, siteJump K Q θ δ u T (i,t)^2 =
      4/auxFloor * (2*energy (K.apply (backward K Q θ u T t))) := by
  let v := backward K Q θ u T t
  have hz : ∑ x, loading K δ v x = 0 := by
    simp only [loading,← sum_div,apply_total,v,backward,advance_center,zero_div]
  have he : (∑ i, siteJump K Q θ δ u T (i,t)^2) =
      2^2 * (2*Fintype.card (Grid N)*(∑ x, loading K δ v x ^ 2)) := by
    rw [← pair_sq_zero_mean _ hz,Fintype.sum_prod_type,sum_comm]
    simp only [siteJump,rowMark,spinMark,terminalMark,terminalLoad,min_eq_left ht,v,mul_pow,
      ← mul_sum]
  rw [he,← energy_loading _ k.hd k.hq,Kac.auxControl]
  unfold v
  have := auxFloor_pos
  field_simp
  ring

theorem Scale.site_square (u : Grid N → ℝ) (T : ℝ) :
    Integrable (fun d => siteJump K Q θ δ u T d ^ 2) (upsilon N Q T) ∧
    (∫ d, siteJump K Q θ δ u T d ^ 2 ∂upsilon N Q T) =
      4/auxFloor*prediction K Q θ u T T := by
  have he := (backward_variance k.invariant k.stable u T).1.integrable.const_mul (4/auxFloor)
  rw [prediction,cumul,min_self,← integral_const_mul]
  exact past_square (div_pos k.hQ (mul_pos (by positivity) auxFloor_pos))
    (site_jump_measurable k.invariant _ _ _ _ _) he (fun _ ht => k.jump_square_density u ht)

end Kawasaki.Auxiliary

