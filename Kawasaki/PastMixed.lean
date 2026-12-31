import Kawasaki.RowBq

/-! Domination of both mixed norms in jump BDG by norms over the full deterministic control. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {T a b L q C R : ℝ} {F : Marked Ω I}

variable {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›}

theorem markLp_of_envelope (hm : PredictableMark 𝓕 a F) {Z : Ω → ℝ}
    (hq : 0 < q) (hi : MemLp Z (ENNReal.ofReal q) μ)
    (hb : ∀ w, ∀ t ∈ Set.Ioc a b, ∀ i, |F t w i| ≤ Z w) (L : ℝ) :
    MarkLp μ a b L F q := by
  have hf : MemLp (Function.uncurry (markValue a F)) (ENNReal.ofReal q)
      (μ.prod (control I a b L)) := by
    apply (hi.comp_fst _).of_le hm.joint.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_control (I := I) a b L)] with z hz
    simp only [Function.uncurry,markValue,Real.norm_eq_abs,max_eq_right hz.1.le]
    exact (hb z.1 _ hz _).trans (le_abs_self _)
  simpa only [ENNReal.toReal_ofReal hq.le,norm_eq_abs,Function.uncurry] using
    (hf.integrable_norm_rpow (by positivity) (by finiteness))

omit [Fintype I] [MeasurableSingletonClass I] [MeasurableSpace I] in
theorem markSize_nonneg (μ : Measure Ω) (a : ℝ) (F : Marked Ω I) (q : ℝ) (d : I × ℝ) :
    0 ≤ markSize μ a F q d :=
  rpow_nonneg (integral_nonneg fun _ => by positivity) _

omit [MeasurableSingletonClass I] in
theorem mixed_le_lp {A : Type} [MeasurableSpace A] {ν ν' : Measure A}
    {f g : A → ℝ} (hν : ν ≤ ν') (hq : 0 < q) (hi : MemLp g (ENNReal.ofReal q) ν')
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ᵐ x ∂ν, f x ≤ |g x|) :
    (∫ x, f x ^ q ∂ν)^q⁻¹ ≤ lpNorm g (ENNReal.ofReal q) ν' := by
  have hg := hi.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hq.le,norm_eq_abs] at hg
  rw [← size_eq_lp hq hi.aestronglyMeasurable,pSize]
  apply rpow_le_rpow (integral_nonneg fun x => rpow_nonneg (hn x) _) _
    (inv_nonneg.mpr hq.le)
  refine le_trans ?_ (integral_mono_measure hν (ae_of_all _ fun _ => by
    change (0:ℝ) ≤ _; positivity) hg)
  apply integral_mono_of_nonneg (ae_of_all _ fun x => rpow_nonneg (hn x) _)
    (hg.mono_measure hν)
  exact hb.mono fun x hx => rpow_le_rpow (hn x) hx hq.le

omit [MeasurableSingletonClass I] in
theorem past_mixed {g : I × ℝ → ℝ} (ht : b ≤ T) (hq : 2 ≤ q)
    (hi : ∀ p : ℝ, p = 2 ∨ p = q → MemLp g (ENNReal.ofReal p) (pastControl I T L))
    (hb : ∀ d : I × ℝ, d.2 ∈ Set.Ioc a b → markSize μ a F q d ≤ |g d|) :
    √(∫ d, markSize μ a F q d ^ 2 ∂control I a b L) +
      (∫ d, markSize μ a F q d ^ q ∂control I a b L)^q⁻¹ ≤
      lpNorm g (ENNReal.ofReal 2) (pastControl I T L) +
        lpNorm g (ENNReal.ofReal q) (pastControl I T L) := by
  have he (p : ℝ) (hp : 0 < p) (hs : p = 2 ∨ p = q) :=
    mixed_le_lp (control_le ht a L) hp (hi p hs) (markSize_nonneg μ a F q)
      ((ae_control a b L).mono hb)
  rw [sqrt_eq_rpow,one_div]
  refine add_le_add ?_ (he q (by linarith) (.inr rfl))
  simpa only [rpow_two] using he 2 (by norm_num) (.inl rfl)

end Kawasaki.JumpSystem

