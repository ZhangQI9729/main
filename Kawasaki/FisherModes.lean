import Kawasaki.ModeIBP

/-! The covariance-weighted second moments of the sine and cosine
coordinates are summable. No convention for a divergent real tsum
is used in this bound. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M D s K : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

theorem read_bound (hD : 0 < D) (z : Spectrum) (i : RealMode) :
    weight D i * (RealMode.read z i)^2 ≤ 4/D * sobTerm (-1) z (-i.1.val) := by
  have hr : 1 ≤ rate i := by
    apply le_trans _ (lowest_omega i.1.nonzero)
    nlinarith [Real.two_le_pi]
  have he : omega (-i.1.val) = rate i := by rw [rate,omega_len,omega_len,freqLen_neg]
  have hp : ‖phase i.2‖ = √2 := by cases i.2 <;> simp [phase]
  have hu : (RealMode.read z i)^2 ≤ 2 * ‖z (-i.1.val)‖^2 := calc
    _ ≤ ‖phase i.2 * z (-i.1.val)‖^2 :=
      sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _)
    _ = _ := by rw [norm_mul,hp,mul_pow,sq_sqrt (by norm_num)]
  apply (mul_le_mul_of_nonneg_left hu (RealMode.weight_pos hD i).le).trans
  rw [sobTerm,he,Real.rpow_neg_one,RealMode.weight,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hi := rate_pos i
  field_simp; linarith

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Little H s}

theorem sobol_sum (hx : AllLp μ X) (hm : Measurable X) (hs : -1 < s) :
    Summable (fun k => ∫ z, sobTerm (-1) (coeff H s (X z)) k ∂μ) := by
  have hi := hx.sobolev hm hs
  have hk (k) : Integrable (fun z => sobTerm (-1) (coeff H s (X z)) k) μ := by
    have hu : AllLp μ (fun z => coeff H s (X z) k) :=
      hx.mono ((coeff_cont _ _ _).measurable.comp hm).aestronglyMeasurable
        (fun _ => coeff_norm _ _ _ k)
    exact (hu 2 (by norm_num)).norm.integrable_sq.const_mul _
  apply summable_of_sum_le (c := ∫ z, ∑' k, sobTerm (-1) (coeff H s (X z)) k ∂μ)
    (fun k => integral_nonneg fun _ => sobTerm_nonneg _ _ _)
  intro S
  rw [← integral_finset_sum _ (fun k _ => hk k)]
  apply integral_mono (integrable_finset_sum _ (fun k _ => hk k)) hi
  exact fun z => ((little_bound H s (X z)).sobolev H hs).1.sum_le_tsum _
    (fun _ _ => sobTerm_nonneg _ _ _)

theorem mode_sum (hx : AllLp μ X) (hm : Measurable X) (hs : -1 < s) (hD : 0 < D) :
    Summable (fun i => weight D i * ∫ z, (coordinates H s (X z) i)^2 ∂μ) := by
  let f (k : HalfWave) := ∫ z, sobTerm (-1) (coeff H s (X z)) (-k.val) ∂μ
  have h₁ : Summable f := (sobol_sum hx hm hs).comp_injective (i := fun k : HalfWave => -k.val)
    (fun _ _ e => Subtype.ext (neg_injective e))
  have h₂ : Summable (fun i : RealMode => f i.1) := by
    apply (summable_prod_of_nonneg (fun i => integral_nonneg fun _ => sobTerm_nonneg _ _ _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simpa [tsum_fintype,two_mul] using h₁.add h₁
  refine (h₂.mul_left (4/D)).of_nonneg_of_le (fun i => mul_nonneg (RealMode.weight_pos hD _).le
    (integral_nonneg fun _ => sq_nonneg _)) (fun i => ?_)
  have hu : AllLp μ (fun z => coeff H s (X z) (-i.1.val)) :=
    hx.mono ((coeff_cont _ _ _).measurable.comp hm).aestronglyMeasurable
      (fun _ => coeff_norm _ _ _ _)
  have hi := (hx.polyPair hm (probe i).support (probe i).z 2 (by norm_num)).integrable_sq
  unfold f
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono (hi.const_mul _)
    (((hu 2 (by norm_num)).norm.integrable_sq.const_mul _).const_mul _)
  intro z
  change weight D i * (coordinates H s (X z) i)^2 ≤ _
  rw [coordinates_eq]
  exact read_bound hD (coeff H s (X z)) i

end Kawasaki.Reversal
