import Kawasaki.UniformMoments

open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
variable {ι ι' : Type} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {l' : Filter ι'} {P : ∀ i, Measure (Ω i)}
  {f g : ∀ i, Ω i → ℝ} {x : ι → ℝ} {t : ℝ} {k : ι' → ι}

namespace Fading

theorem moments (h : Fading l P f) : Moments l P f :=
  fun p hp => ⟨1,one_pos,h p hp 1 one_pos⟩

theorem mono (h : Fading l P f) (he : ∀ᶠ i in l, ∀ᵐ w ∂P i, |g i w| ≤ |f i w|) :
    Fading l P g := by
  intro p hp ε hε
  filter_upwards [h p hp ε hε,he] with i hi h'
  exact hi.mono (h'.mono fun _ hw => pow_le_pow_left₀ (abs_nonneg _) hw p) le_rfl

theorem comp (h : Fading l P f) (hk : Tendsto k l' l) :
    Fading l' (fun i => P (k i)) (fun i w => f (k i) w) :=
  fun p hp ε hε => hk.eventually (h p hp ε hε)

theorem add (h : Fading l P f) (k : Fading l P g) :
    Fading l P (fun i w => f i w + g i w) := by
  intro p hp ε hε
  let a := ε/(2*2^p)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [h p hp a ha,k p hp a ha] with i hi hj
  exact (hi.add_pow hj).increase (by unfold a; field_simp; linarith)

theorem mul (h : Fading l P f) (k : Moments l P g) :
    Fading l P (fun i w => f i w * g i w) := by
  intro p hp ε hε
  obtain ⟨A,hA,ha⟩ := k (2*p) (by positivity)
  let t := ε/(2*A)
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [h (2*p) (by positivity) (t*ε/2) (by positivity), ha] with i hi hj
  simp_rw [mul_comm (f i _)]
  apply (hj.mul_pow hi ht).increase
  have he : t*A = ε/2 := by unfold t; field_simp
  rw [he,← mul_div_assoc,← mul_assoc t⁻¹,inv_mul_cancel₀ ht.ne',one_mul]
  linarith

theorem abs (h : Fading l P f) : Fading l P (fun i w => |f i w|) :=
  h.mono (by simp)

variable [∀ i, IsProbabilityMeasure (P i)]

theorem scalar (hx : Tendsto x l (𝓝 0)) : Fading l P (fun i _ => x i) := by
  intro p hp ε hε
  have he := hx.abs.pow p
  rw [abs_zero,zero_pow hp.ne'] at he
  filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
  exact (Upper.const _).increase hi.le

theorem of_large (h : ∀ p : ℕ, ∃ q : ℕ, p ≤ q ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in l, Upper (P i) (fun w => |f i w|^q) ε) : Fading l P f := by
  intro p hp ε hε
  obtain ⟨q,hq,hg⟩ := h p
  let b := min (ε/2) 1
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := min_le_right _ _
  have hb'' : b ≤ ε/2 := min_le_left _ _
  have ht : 0 < b^(q-p) := by positivity
  filter_upwards [hg (b^(q-p)*(ε/2)) (by positivity)] with i hi
  apply ((Upper.const b).add (hi.scale (inv_pos.mpr ht).le)).mono
  · refine ae_of_all _ fun w => ?_
    rcases le_total |f i w| b with hu|hu
    · exact ((pow_le_pow_left₀ (abs_nonneg _) hu p).trans
        (pow_le_of_le_one hb.le hb' hp.ne')).trans (le_add_of_nonneg_right (by positivity))
    · refine le_add_of_nonneg_of_le hb.le ((le_inv_mul_iff₀ ht).mpr ?_)
      convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hu (q-p))
        (by positivity : 0 ≤ |f i w|^p) using 1
      rw [← pow_add,Nat.sub_add_cancel hq]
  · rw [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
    linarith

end Fading
end Kawasaki.Auxiliary
