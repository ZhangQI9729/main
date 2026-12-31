import Kawasaki.CutDynkin

/-! Approximation in law of each fixed-time Dynkin martingale
by continuous-at-the-limit functionals of the field. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T t : ℝ} {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {S B : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Fintype (B n)]
    {J : ∀ n, JumpSystem (S n) (B n)} {ℓ : ∀ n, (J n).Schedule}
    {X : ∀ n, ℝ → Ω n → S n} {hx : ∀ n, Chain (ℓ n) (μ n) (X n)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : ∀ n, S n → E}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : ℝ → W → E} {hm : ∀ t, Measurable (Y t)}
    {hc : ∀ w, ContinuousOn (fun r => Y r w) (Ici 0)}
    {f g : ∀ n, S n → ℝ} {v u : E → ℝ} {b : ℕ → E → ℝ}
    {A D : ℝ → W → ℝ}

def DriftApprox (μ : ∀ n, Measure (Ω n)) (X : ∀ n, ℝ → Ω n → S n)
    (J : ∀ n, JumpSystem (S n) (B n)) (F : ∀ n, S n → E) (T : ℝ)
    (f : ∀ n, S n → ℝ) (b : ℕ → E → ℝ) :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun p : ℕ × ℕ => (μ p.2).real
    {w | δ < peak (occupation (X p.2) ((J p.2).L (f p.2) - b p.1 ∘ F p.2) 0) 0 T w})
      (atTop.curry atTop) (𝓝 0)

def dynkinArray (J : ∀ n, JumpSystem (S n) (B n))
    (X : ∀ n, ℝ → Ω n → S n) (f : ∀ n, S n → ℝ) :=
  fun n => (J n).dynkin (X n) (f n) 0

structure DriftTest (μ : ∀ n, Measure (Ω n)) (X : ∀ n, ℝ → Ω n → S n)
    (J : ∀ n, JumpSystem (S n) (B n)) (F : ∀ n, S n → E)
    (P : Measure W) (Y : ℝ → W → E) (T : ℝ) (f : ∀ n, S n → ℝ)
    (v : E → ℝ) (b : ℕ → E → ℝ) (A : ℝ → W → ℝ) : Prop where
  cont : Continuous v
  match_field : ∀ᶠ n in atTop, f n = v ∘ F n
  cuts : ∀ j, Continuous (b j)
  drift : DriftApprox μ X J F T f b
  remove : UniformProb P T (fun j => integrated Y (b j)) A
  fourth : ∀ t ∈ Icc 0 T, FourthBound μ (fun n => dynkinArray J X f n t)

namespace ChainLimit
variable (hl : ChainLimit hx F P hm hc T)
    (hu : DriftTest μ X J F P Y T f v b A)
    (hd : AdaptedVersion P (naturalPast hm) T A D)
include hl hu hd

omit [NormedSpace ℝ E] [CompleteSpace E] [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure P] hl in
theorem adapted_test (ht : t ∈ Icc 0 T) :
    Measurable[naturalPast hm t] (fluctuation Y v D t) := by
  have hm' : StronglyAdapted (naturalPast hm) Y := Filtration.stronglyAdapted_natural _
  exact ((hu.cont.measurable.comp (hm' t).measurable).sub
    (hu.cont.measurable.comp ((hm' 0).measurable.mono ((naturalPast hm).mono ht.1) le_rfl))).sub
    (hd.adapted t ht)

theorem approx (ht : t ∈ Icc 0 T) :
    ApproxLaw μ (fun n => (hx n).window T (F n)) P (continuousWindow Y hc T)
      (fun n => dynkinArray J X f n t) (fluctuation Y v D t) := by
  have hm' (n) : Measurable (dynkinArray J X f n t) :=
    (((hx n).dynkin_adapted (f n) 0 t).measurable.mono ((hx n).past.le t) le_rfl)
  refine ⟨hm', (adapted_test hu hd ht).mono ((naturalPast hm).le t) le_rfl,
    fun j => DPath.cutTest hl.nonneg v (b j) t,?_,?_,?_⟩
  · exact fun j => ae_of_all _ fun w =>
      DPath.cutTest_cont hl.nonneg hu.cont (hu.cuts j) ht.1 (hl.observes.cont w)
  · intro δ hδ ε hε
    have he := (hu.drift _ hδ).eventually (ge_mem_nhds hε)
    filter_upwards [eventually_curry_iff.mp he] with j hj
    filter_upwards [hu.match_field,hj] with n hn hn'
    exact (measureReal_mono (fun w hw => lt_of_lt_of_le hw
      ((hx n).dynkin_error hl.nonneg (F n) v (b j) hn ht w)) (measure_ne_top _ _)).trans hn'
  intro δ hδ ε hε
  filter_upwards [((hu.remove.congr hd.equal) _ hδ).eventually (ge_mem_nhds hε)] with j hj
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hj
  intro w hw
  refine ⟨t,ht,?_⟩
  rw [mem_setOf_eq] at hw
  rw [continuousWindow_test hl.nonneg hc v (b j) ht,dist_fluctuation] at hw
  exact hw

end ChainLimit
end Kawasaki
