import Kawasaki.StepPath
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Choose a measurable modification with càdlàg paths everywhere.
Equality at each deterministic time is proved by Borel--Cantelli. -/
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → S}

structure Chain (ℓ : J.Schedule) (μ : Measure Ω) (X : ℝ → Ω → S) : Prop
    extends RawChain ℓ μ X where
  regular : ∀ w, StepPath (fun t => X t w)

namespace RawChain
variable (h : RawChain ℓ μ X)
include h

theorem modification {Y : ℝ → Ω → S} (hy : ∀ t x, MeasurableSet {w | Y t w = x})
    (he : ∀ t, Y t =ᵐ[μ] X t) : RawChain ℓ μ Y where
  event := hy
  laws D := by
    have hd : ∀ᵐ w ∂μ, ∀ t ∈ D, Y t w = X t w :=
      (eventually_all_finset D).mpr (fun t _ => he t)
    constructor
    · intro t _ f
      exact (integral_congr_ae ((he t).mono fun _ hw => congrArg f hw)).trans
        (h.marginal t f)
    · intro s hs t ht hst H hH f
      have hu : ∀ᵐ w ∂μ, H (fun r => Y r w) = H (fun r => X r w) :=
        hd.mono fun w hw => hH _ _ (fun r hr _ => hw r hr)
      apply Eq.trans _ (((h.laws D).markov s hs t ht hst H hH f).trans _)
      · exact integral_congr_ae ((hu.and (he t)).mono fun w hw =>
          congrArg₂ (· * ·) hw.1 (congrArg f hw.2))
      · exact integral_congr_ae ((hu.and (he s)).mono fun w hw =>
          congrArg₂ (· * ·) hw.1.symm (congrArg _ hw.2.symm))

variable [IsProbabilityMeasure μ]

theorem eventually_right (t : ℝ) :
    ∀ᵐ w ∂μ, ∀ᶠ n in atTop, X (nearRight t n) w = X t w := by
  classical
  let A n := {w | X t w ≠ X (nearRight t n) w}
  have hc := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left J.ceiling
  have he (n : ℕ) : μ (A n) ≤ ENNReal.ofReal (J.ceiling * (1/2)^n) := by
    have hs := nearRight_spec t n
    have hz := (h.change_measure hs.2.1.le).trans
      (mul_le_mul_of_nonneg_left (show nearRight t n - t ≤ (1/2:ℝ)^n by linarith [hs.2.2])
        J.ceiling_nonneg)
    exact (ENNReal.ofReal_toReal (measure_ne_top μ (A n))).symm.le.trans (ENNReal.ofReal_le_ofReal hz)
  have hA : (∑' n, μ (A n)) ≠ ∞ :=
    ne_top_of_le_ne_top hc.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum he)
  filter_upwards [ae_eventually_notMem hA] with w hw
  exact hw.mono fun n hn => (not_not.mp hn).symm

theorem regular_version :
    ∃ Y : ℝ → Ω → S, Chain ℓ μ Y ∧ ∀ t, Y t =ᵐ[μ] X t := by
  classical
  obtain ⟨N,hN,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h.rational_limits)
  have hg (w : Ω) (hw : w ∉ N) : RationalLimits (fun t => X t w) :=
    Classical.byContradiction fun h' => hw (hN h')
  let Y (t : ℝ) (w : Ω) := if hw : w ∈ N then X 0 w else (hg w hw).path t
  have he (t : ℝ) : Y t =ᵐ[μ] X t := by
    have hn : ∀ᵐ w ∂μ, w ∉ N := ae_iff.mpr (by simpa using h0)
    filter_upwards [hn,h.eventually_right t] with w hw he
    obtain ⟨n,hn',hn''⟩ := ((hg w hw).eventually t |>.and he).exists
    exact (dif_neg hw).trans (hn'.symm.trans hn'')
  have hme (t : ℝ) (x : S) : MeasurableSet {w | Y t w = x} := by
    have hh : {w | Y t w = x} = (N ∩ {w | X 0 w = x}) ∪
        (Nᶜ ∩ ⋃ m : ℕ, ⋂ n ≥ m, {w | X (nearRight t n) w = x}) := by
      ext w
      by_cases hw : w ∈ N
      · simp [Y,hw]
      simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,hw,false_and,not_false_eq_true,
        true_and,false_or,Set.mem_iUnion,Set.mem_iInter,Set.mem_setOf_eq,Y,dif_neg]
      rw [← eventually_atTop]
      have hr := (hg w hw).eventually t
      exact ⟨fun h' => hr.mono fun _ hn => hn.trans h',
        fun h' => ((hr.and h').exists.elim fun _ hn => hn.1.symm.trans hn.2)⟩
    rw [hh]
    exact (hm.inter (h.event _ _)).union (hm.compl.inter
      (MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => h.event _ _))
  refine ⟨Y,⟨h.modification hme he,?_⟩,he⟩
  intro w
  by_cases hw : w ∈ N
  · simp only [Y,dif_pos hw]
    exact ⟨fun t => ⟨t+1,by linarith,fun _ _ _ => rfl⟩,
      fun t => ⟨t-1,by linarith,X 0 w,fun _ _ _ => rfl⟩⟩
  · simp only [Y,dif_neg hw]
    exact (hg w hw).step

end RawChain

theorem chain_exists (ℓ : J.Schedule) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → S),
      IsProbabilityMeasure μ ∧ Chain ℓ μ X := by
  obtain ⟨Ω,m,μ,X,hμ,h⟩ := raw_exists ℓ
  obtain ⟨Y,hy,_⟩ := h.regular_version
  exact ⟨Ω,m,μ,Y,hμ,hy⟩

end Kawasaki.JumpSystem
