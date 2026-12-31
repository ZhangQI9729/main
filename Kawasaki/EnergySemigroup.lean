import Kawasaki.EnergyCondition

/-! Chapman–Kolmogorov holds everywhere by full support and continuity. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction
variable {X : ℝ → W → Phase} {E : Evolution H M D ν A χ σ T}
  {μ : Measure Phase} {Φ : ProbabilityMeasure Spectrum}

theorem pairing_ext [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {f g : Phase →ᵇ ℝ}
    (h : ∀ z : Phase →ᵇ ℝ, (∫ x, z x * f x ∂μ) = ∫ x, z x * g x ∂μ) :
    (⇑f : Phase → ℝ) = g := by
  let z := f-g
  have hz : (∫ x, z x * z x ∂μ) = 0 := by
    have he (x) : z x * z x = z x * f x - z x * g x :=
      mul_sub (z x) (f x) (g x)
    simp_rw [he]
    erw [integral_sub ((z*f).integrable μ) ((z*g).integrable μ)]
    exact sub_eq_zero.mpr (h z)
  have ha : ∀ᵐ x ∂μ, z x * z x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (f := fun x => z x*z x)
      (ae_of_all _ fun _ => mul_self_nonneg _) ((z*z).integrable μ)).mp hz
  have hb : ∀ᵐ x ∂μ, f x = g x := by
    filter_upwards [ha] with x hx
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hx)
  exact Continuous.ext_on (Measure.dense_of_ae hb) f.continuous g.continuous fun _ hx => hx

variable [IsProbabilityMeasure P]

theorem RestartLaw.pair (h : RestartLaw P 𝓕 X E) (hs : 0 ≤ s)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) (g f : Phase →ᵇ ℝ) :
    (∫ w, g (X 0 w) * f (X (s+T) w) ∂P) =
      ∫ w, g (X 0 w) * E.applyTest f (X s w) ∂P :=
  h.conditional hs (hm _ hs)
    (g.continuous.measurable.comp ((hm _ le_rfl).mono (𝓕.mono hs) le_rfl))
    (fun _ => g.norm_coe_le_norm _) f.continuous.measurable f.norm_coe_le_norm

theorem RestartLaw.first (h : RestartLaw P 𝓕 X E)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) (g f : Phase →ᵇ ℝ) :
    (∫ w, g (X 0 w) * f (X T w) ∂P) =
      ∫ x, g x * E.applyTest f x ∂P.map (X 0) := by
  erw [integral_map ((hm _ le_rfl).mono (𝓕.le _) le_rfl).aemeasurable
    (g.continuous.mul (E.feller f)).aestronglyMeasurable]
  simpa only [zero_add] using h.pair le_rfl hm g f

theorem semigroup {F : Evolution H M D ν A χ σ s}
    {R : Evolution H M D ν A χ σ (s+T)} (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t))
    (hs : RestartLaw P 𝓕 X F) (ht : RestartLaw P 𝓕 X E) (hr : RestartLaw P 𝓕 X R)
    (hp : (P.map (X 0)).IsOpenPosMeasure) :
    R.transition = E.transition ∘ₖ F.transition := by
  refine Kernel.ext fun x => law_ext fun f => ?_
  rw [E.comp_eq F f]
  have he : (⇑(R.applyTest f) : Phase → ℝ) = F.applyTest (E.applyTest f) := by
    apply pairing_ext (μ := P.map (X 0))
    intro g
    rw [← hr.first hm g f,ht.pair F.G.ht hm g f,hs.first hm g (E.applyTest f)]
  exact congrFun he x

end Kawasaki.Energy

