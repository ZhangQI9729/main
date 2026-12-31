import Kawasaki.ReverseMarkov

/-! Càdlàg reversal on the whole time axis. There is no jump at
a fixed deterministic time. No equality at random jump times is needed. -/
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem.Chain
variable {S B Ω : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S}

def before (t : ℝ) (n : ℕ) := t-(1/2:ℝ)^n

section Left
variable (h : Chain ℓ μ X)
include h

theorem left_eventual (t : ℝ) (w : Ω) :
    ∀ᶠ n in atTop, X (before t n) w = h.leftState t w := by
  obtain ⟨v,hv,hz⟩ := (h.regular w).pre_spec t
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr hv))] with n hn
  exact hz _ (by unfold before; linarith) (sub_lt_self _ (by positivity))

theorem left_measurable (t : ℝ) (x : S) : MeasurableSet {w | h.leftState t w = x} := by
  have he : {w | h.leftState t w = x} = ⋃ m : ℕ, ⋂ n ≥ m, {w | X (before t n) w = x} := by
    ext w
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter,← eventually_atTop]
    exact ⟨fun he => (h.left_eventual t w).mono fun _ hn => hn.trans he,
      fun he => ((h.left_eventual t w).and he).exists.elim fun _ hn => hn.1.symm.trans hn.2⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => h.event _ _

theorem no_fixed_jump [IsProbabilityMeasure μ] (t : ℝ) : h.leftState t =ᵐ[μ] X t := by
  classical
  let A n := {w | X (before t n) w ≠ X t w}
  have hc := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left J.ceiling
  have he (n : ℕ) : μ (A n) ≤ ENNReal.ofReal (J.ceiling * (1/2)^n) := by
    have hst : before t n ≤ t := sub_le_self _ (by positivity)
    have hz := h.change_measure hst
    rw [before,sub_sub_cancel] at hz
    exact (ENNReal.ofReal_toReal (measure_ne_top μ (A n))).symm.le.trans (ENNReal.ofReal_le_ofReal hz)
  have hA : (∑' n, μ (A n)) ≠ ∞ :=
    ne_top_of_le_ne_top hc.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum he)
  filter_upwards [ae_eventually_notMem hA] with w hw
  obtain ⟨n,hn,hn'⟩ := ((h.left_eventual t w).and hw).exists
  exact hn.symm.trans (not_not.mp hn')

def rev (h : Chain ℓ μ X) (T t : ℝ) := h.leftState (T-t)

theorem rev_step (T : ℝ) (w : Ω) : StepPath (fun t => h.rev T t w) := by
  have hb := (h.regular w).backward
  constructor
  · intro t
    obtain ⟨u,hu,he⟩ := hb.1 (t-T)
    refine ⟨u+T,by linarith,fun r htr hr => ?_⟩
    have hx := he (r-T) (by linarith) (by linarith)
    simpa only [neg_sub] using hx
  · intro t
    obtain ⟨v,hv,z,he⟩ := hb.2 (t-T)
    refine ⟨v+T,by linarith,z,fun r hvr hrt => ?_⟩
    have hx := he (r-T) (by linarith) (by linarith)
    simpa only [neg_sub] using hx

theorem rev_integral (T s t : ℝ) (f : S → ℝ) (w : Ω) :
    occupation (h.rev T) f s t w = occupation X f (T-t) (T-s) w := by
  rw [occupation,← h.left_integral]
  exact intervalIntegral.integral_comp_sub_left (fun u => f (h.leftState u w)) T

end Left

variable [IsProbabilityMeasure μ] [Nonempty S] {p : S → ℝ} {hsym : J.Symmetric p}
    {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1} (h : Chain (stationary hsym hp h1) μ X)
include h

theorem reverse (T : ℝ) : Chain (stationary hsym hp h1) μ (h.rev T) :=
  ⟨(h.reverse_raw T).modification (fun _ => h.left_measurable _)
    (fun _ => h.no_fixed_jump _),h.rev_step T⟩

theorem forward_backward (T s t : ℝ) (hst : s ≤ t) (ht : t ≤ T) (f : S → ℝ) :
    ∀ᵐ w ∂μ,
      J.dynkin X f s t w + J.dynkin (h.rev T) f 0 (T-s) w -
        J.dynkin (h.rev T) f 0 (T-t) w = -2 * occupation X (J.L f) s t w ∧
      J.dynkin X f s t w - (J.dynkin (h.rev T) f 0 (T-s) w -
        J.dynkin (h.rev T) f 0 (T-t) w) = 2*(f (X t w)-f (X s w)) := by
  filter_upwards [h.no_fixed_jump s,h.no_fixed_jump t] with w hs' ht'
  have he := (h.reverse T).dynkin_increment f (sub_nonneg.mpr ht) (sub_le_sub_left hst T) w
  rw [add_sub_assoc,he,dynkin_of_le hst,dynkin_of_le (sub_le_sub_left hst T),
    h.rev_integral]
  simp only [rev,sub_sub_cancel,hs',ht']
  constructor <;> ring

end Kawasaki.JumpSystem.Chain
