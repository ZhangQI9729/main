import Kawasaki.GaussianWaveIBP

/-! Coordinate-dependent motion between the observed coordinates
and independent Gaussian coordinates. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Chaos
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r θ : ι → ℝ} {X : Ω → ι → ℝ} {g : ι → Ω → ℝ} {i : ι} {t : ℝ}

open Complex (I)

def rotate (X : Ω → ι → ℝ) (r : ι → ℝ) (t : ℝ) (z : Ω × (ι → ℝ)) (i : ι) :=
  cos (r i*t)*X z.1 i + sin (r i*t)*z.2 i

def cpart (r θ : ι → ℝ) (t : ℝ) (i : ι) := θ i*cos (r i*t)
def spart (r θ : ι → ℝ) (t : ℝ) (i : ι) := θ i*sin (r i*t)

def rotationWeight (g : ι → Ω → ℝ) (r : ι → ℝ) (z : Ω × (ι → ℝ)) :=
  ∑ i, r i * g i z.1 * z.2 i

omit [Fintype ι] in
theorem rotate_joint (hx : Measurable X) (r : ι → ℝ) :
    Measurable (fun z : (Ω × (ι → ℝ)) × ℝ => rotate X r z.2 z.1) := by
  unfold rotate; fun_prop

omit [Fintype ι] in
theorem rotate_meas (hx : Measurable X) (r : ι → ℝ) (t : ℝ) :
    Measurable (rotate X r t) := by unfold rotate; fun_prop

theorem rotation_meas (hg : ∀ i, Measurable (g i)) (r : ι → ℝ) : Measurable (rotationWeight g r) :=
  Finset.measurable_sum _ fun i _ => (measurable_const.mul ((hg i).comp measurable_fst)).mul
    ((measurable_pi_apply i).comp measurable_snd)

omit [MeasurableSpace Ω] in
theorem wave_split (X : Ω → ι → ℝ) (r θ : ι → ℝ) (t : ℝ) (z : Ω × (ι → ℝ)) :
    wave θ (rotate X r t z) =
      wave (cpart r θ t) (X z.1) * wave (spart r θ t) z.2 := by
  simp only [wave,← charWave_add,form_apply,lin,rotate,cpart,spart,mul_add,Finset.sum_add_distrib,
    mul_assoc]

omit [IsProbabilityMeasure P] in
theorem cf_rotate (P : Measure Ω) (u : ι → ℝ) (X : Ω → ι → ℝ) (r θ : ι → ℝ) (t : ℝ)
    [SFinite P] :
    cf (P.prod (normalProduct u)) (rotate X r t) θ =
      cf P X (cpart r θ t) * cf (normalProduct u) id (spart r θ t) := by
  simp only [cf,wave_split,id_eq]
  exact integral_prod_mul (fun z => wave (cpart r θ t) (X z)) (fun y => wave (spart r θ t) y)

theorem rotate_moment (hX : Measurable X) (hg : ∀ i, Integrable (g i) P)
    (u r θ : ι → ℝ) (t : ℝ) :
    moment (P.prod (normalProduct u)) (rotate X r t) θ (rotationWeight g r) =
      ∑ i, (r i:ℂ)*moment P X (cpart r θ t) (g i)*
        moment (normalProduct u) id (spart r θ t) (fun y => y i) := by
  let F (i : ι) (x : Ω) := (r i:ℂ)*((g i x:ℂ)*wave (cpart r θ t) (X x))
  let G (i : ι) (y : ι → ℝ) := (y i:ℂ)*wave (spart r θ t) y
  have he (z : Ω × (ι → ℝ)) :
      (rotationWeight g r z:ℂ) * wave θ (rotate X r t z) = ∑ i, F i z.1*G i z.2 := by
    rw [wave_split,rotationWeight,Complex.ofReal_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_mul,F,G]; ring
  have hi (i) : Integrable (fun z : Ω × (ι → ℝ) => F i z.1 * G i z.2)
      (P.prod (normalProduct u)) :=
    ((moment_int hX (cpart r θ t) (hg i)).const_mul (r i:ℂ)).mul_prod
      (moment_int measurable_id (spart r θ t) (normal_lp u i).integrable)
  simp_rw [moment,he]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prod_mul (F i) (G i)]
  simp only [F,G,integral_const_mul,id_eq]

end Kawasaki.Reversal
