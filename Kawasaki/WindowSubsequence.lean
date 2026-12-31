import Kawasaki.WindowLawLift

/-! p:subseq-mp. Arbitrary starting laws. The limiting drift approximation follows from the Wick limit itself. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {ℓ : ∀ n, ((K n).gridHeat (β n) ha b).Schedule}
    {hx : ∀ n, Chain (ℓ n) (μ n) (X n)}
variable {ν A χ M : ℝ} {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W} {G L : W × ℝ → Rough H} {D : ℝ → W → ClassicalDual}
    {Z : W → DPath T (Little H (-s))} {hs : 0 < s}


theorem subsequence_problem
    (ht : 0 ≤ T) (hs : 0 < s) (hs' : s ≤ 1) (hr : ∀ n, (ℓ n).Runs 0)
    (hd : 0 < d) (hb : b < 1) (hn : Tendsto size atTop atTop)
    (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant) (hc : 0 ≤ χ)
    (hl : WeakLimit μ (fun n => (hx n).window T (observedField H (-s) K d b n)) P Z)
    (hz : ∀ᵐ w ∂P, ∀ t : Window T, classical (fromLittle H s (Z w t)) = D t w)
    (hD : ∀ t ∈ Icc 0 T, Measurable (D t))
    (hreg : ∀ r : ℝ, 0 < r → ∀ᵐ w ∂P, ∃ f : C(Window T,Little H (-r)),
      ∀ t, classical (fromLittle H r (f t)) = D t w)
    (hm : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, (D t w).real ∧ (D t w).eval (basis 0) = M)
    (hw : 0 < χ → ∃ U V : WickClass H W T, LimitsInTime P D (wickScale a d ν) T 2 U ∧
      LimitsInTime P D (wickScale a d ν) T 3 V)
    (hbr : LatticeBracket μ X K β ha d b T)
    (hu : LatticeDrift μ X K β ha ρ (wickScale a d ν) d b ν A χ T) :
    WindowProblem H P.completion (completedPast P (distributionPast ht hD))
      (fun t => D t ∘ project P) M a d ν A χ T := by
  have had (t) (hu : t ∈ Icc 0 T) : Measurable[distributionPast ht hD t] (D t) := by
    simpa only [clipTime_eq hu] using distributionPast.adapted (hT := ht) (hD := hD) t
  obtain ⟨Y,he⟩ := regular_versions_on had hreg ht
  have he' : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w := by
    filter_upwards [he] with w hw t hu
    rw [hw _ hu.1,clipTime_eq hu]
  have hy := Y.mass_of_dual (D := fun t => D (clipTime T t)) he
    (hm.mono fun _ hw t _ => hw _ (clipTime_mem ht t))
  have hreal : ∀ᵐ w ∂P, ∀ t, RealSpectrum (coeff H (-1) (Y.state zero_lt_one t w)) :=
    hy.mono fun _ h t => (h _ (le_max_left 0 t) _ zero_lt_one).2
  have hv : ∃ G L : W × ℝ → Rough H, 0 < χ →
      DualWickOn P D (wickScale a d ν) T 2 G ∧ DualWickOn P D (wickScale a d ν) T 3 L := by
    rcases hc.eq_or_lt with hχ|hχ
    · exact ⟨0,0,fun hi => (hi.ne hχ).elim⟩
    obtain ⟨_,_,hU,hV⟩ := hw hχ
    obtain ⟨G,_,hg⟩ := hU.realize he'
    obtain ⟨L,_,hl⟩ := hV.realize he'
    exact ⟨G,L,fun _ => ⟨hg,hl⟩⟩
  obtain ⟨G,L,hv⟩ := hv
  have hL (hn : χ ≠ 0) := (hv (hc.lt_of_ne hn.symm)).2.transfer he'
  have hv' : RemoveDrift P (Y.state zero_lt_one) (fun t w => L (w,t)) (wickScale a d ν) ν A χ T := by
    by_cases hχ : χ = 0
    · rw [hχ]; exact remove_linear _ _ _ _ _ _
    exact WickOn.removeDrift (hL hχ) _ _ _
  have hch := weak_window_chain ht hr (weak_window_lift ht hs hs' hl hz he')
  have hmp : MartingaleIdentities P Y.history (Y.state zero_lt_one)
      (fun t w => L (w,t)) a d ν A χ T := field_mp hch hd hb hn hk hbr hu hv'
  obtain ⟨N,hN,hb⟩ := hmp
  have hi : DualIdentities P Y.history D L a d ν A χ T := by
    refine ⟨N,fun p => ?_,fun p =>
      ⟨(hb p p).left.zero,(hb p p).left.cont,(hb p p).left.mart⟩,fun p q => ?_⟩
    · filter_upwards [hN p,he',weak_eq_on (ν := ν) (A := A) hreal hL] with w hw hx hy t hu
      exact (hw _ hu).trans ((p.distribution_congr hu hx).trans (hy p t hu)).symm
    unfold Probe.bracketCoeff
    rw [← Probe.energy_integral]
    exact (hb p q).product
  refine ⟨fun t ht => (had _ ht).comp (project_past P _ _),hreg,hm,
    asTimeLp (timeLaw T) 8 G ∘ project P,asTimeLp (timeLaw T) 8 L ∘ project P,
    fun hp => ⟨(hv hp).1.2.2,(hv hp).2.2.2⟩,?_⟩
  rw [← distributionPast.completed he]
  have hj : DualIdentities P Y.history D
      (WickClass.values (asTimeLp (timeLaw T) 8 L)) a d ν A χ T := by
    apply hi.change_version _ hc
    intro hp
    filter_upwards [(hv hp).2.2.1] with w hw
    simp only [WickClass.values,asTimeLp_eq hw]
    exact hw.coeFn_toLp.symm
  obtain ⟨B,heq,hb,hp⟩ := hj
  exact ⟨fun p t => B p t ∘ project P,heq,fun p =>
    ⟨by change B p 0 ∘ project P = 0; rw [(hb p).1]; rfl,(hb p).2.1,(hb p).2.2.completed⟩,fun p q => (hp p q).completed⟩

end Kawasaki

