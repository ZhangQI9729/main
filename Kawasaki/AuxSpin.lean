import Kawasaki.ExchangeChain

/-! §3 (e:auxspin) with the drift evaluated at the pre-jump state.
The exceptional null set is common to all times and all sites. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki
open JumpSystem

theorem JumpSystem.Chain.all_times {S B Ω : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℝ → Ω → S} (h : Chain ℓ μ X)
    {P : S → Prop} (hp : ∀ t, ∀ᵐ w ∂μ, P (X t w)) :
    ∀ᵐ w ∂μ, ∀ t, P (X t w) ∧ P (h.leftState t w) := by
  have he : ∀ᵐ w ∂μ, ∀ q : ℚ, P (X q w) := ae_all_iff.mpr fun q => hp q
  filter_upwards [he] with w hw
  intro t
  obtain ⟨u,hu,h'⟩ := (h.regular w).1 t
  obtain ⟨v,hv,h''⟩ := (h.regular w).pre_spec t
  obtain ⟨p,hp1,hp2⟩ := exists_rat_btwn hu
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hv
  exact ⟨(congrArg P (h' p hp1.le hp2)).mp (hw p),(congrArg P (h'' q hq1 hq2)).mp (hw q)⟩

namespace Kac
variable {I B Ω : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {k : Kac I} {β α Q : ℝ} {m : ℤ}
    {hm : |m| ≤ (Fintype.card I : ℤ)} {hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → Config I}

theorem stationary_sector {J : JumpSystem (Config I) B} {ℓ : J.Schedule}
    (h : Chain ℓ μ X) (he : ∀ t, ℓ.mass t = k.gibbs β m)
    (hm : |m| ≤ (Fintype.card I : ℤ)) (hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]) :
    ∀ᵐ w ∂μ, ∀ t, mag (X t w) = m ∧ mag (h.leftState t w) = m := by
  apply h.all_times (P := fun σ => mag σ = m)
  intro t
  let A := {w | mag (X t w) ≠ m}
  have ha : MeasurableSet A := by
    have hh := (measurable_of_countable mag).comp (h.measurable t)
    exact (measurableSet_eq_fun hh measurable_const).compl
  let f (σ : Config I) : ℝ := if mag σ = m then 0 else 1
  have hf : (∫ σ, f σ ∂(k.canonical β m hm hp : Measure (Config I))) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [k.canonical_support β m hm hp] with σ hσ
    exact if_pos hσ
  have hu := h.marginal t f
  rw [he t,← k.canonical_integral β m hm hp,hf] at hu
  have hfun : (fun w => f (X t w)) = A.indicator 1 := by
    funext w
    by_cases hx : mag (X t w) = m <;> simp [f,A,hx]
  rw [hfun,integral_indicator_one ha] at hu
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hu)

variable [Nonempty I] {hQ : 0 ≤ Q} (h : Chain (k.auxStationary β hQ m hm hp) μ X)
include h

theorem aux_spin_decomposition (hβ : |β| ≤ 2)
    (hm' : |(m:ℝ)/Fintype.card I| ≤ 1/2) (a : ℝ) :
    let J := k.auxSystem β hQ
    let M (z : I) := J.dynkin X (fun σ => spin σ z) a
    (∀ z, Martingale (M z) h.past μ ∧ (∀ t, MemLp (M z t) 2 μ) ∧ ∀ w, M z a w = 0) ∧
    (∀ᵐ w ∂μ, ∀ t, (∑ z, k.auxError β (h.leftState t w) z) = 0 ∧
      (∀ z, |k.auxError β (h.leftState t w) z| ≤ 4*rateCost/Fintype.card I) ∧
      (a ≤ t → ∀ z, spin (X t w) z - spin (X a w) z =
        (∫ r in a..t, Q*(k.auxTarget β (h.leftState r w) z - spin (h.leftState r w) z +
          k.auxError β (h.leftState r w) z)) + M z t w)) := by
  constructor
  · intro z
    obtain ⟨hm₁,hm₂⟩ := h.dynkin_martingale (fun σ => spin σ z) (k.aux_runs β hQ m hm hp a)
    exact ⟨hm₁,hm₂,fun w => dynkin_start _ _ _ _ w⟩
  · have hs := stationary_sector (k := k) (β := β) h (fun _ => rfl) hm hp
    filter_upwards [hs] with w hw
    have hσ (t : ℝ) : |spinMean (h.leftState t w)| ≤ 1/2 := by
      rw [spinMean,(hw t).2]; exact hm'
    intro t
    refine ⟨k.auxError_sum β _,k.auxError_bound β _ hβ (hσ t),fun hat z => ?_⟩
    have he (r : ℝ) := k.auxGenerator_spin β (h.leftState r w)
      ((hσ r).trans_lt (by norm_num)) Q z
    rw [dynkin_of_le hat,← h.left_integral,auxSystem_L]
    simp_rw [he]
    ring

theorem aux_spin_bracket (a : ℝ) (u : I → ℝ) :
    let J := k.auxSystem β hQ
    Martingale (J.covResidual X (spinLinear u) (spinLinear u) a) h.past μ ∧
    IsPredictable (afterStart h.past a)
      (fun t => J.compensator X (spinLinear u) (spinLinear u) a t.val) ∧
    ∀ t ≥ a, ∀ w, J.compensator X (spinLinear u) (spinLinear u) a t w =
      ∫ r in a..t, k.auxBracket β Q (h.leftState r w) u := by
  refine ⟨h.product_martingale _ _ (k.aux_runs β hQ m hm hp a),
    h.compensator_predictable _ _ _,?_⟩
  intro t ht w
  rw [compensator,max_eq_right ht,← h.left_integral]
  simp_rw [auxSystem_bracket]

end Kac
end Kawasaki
