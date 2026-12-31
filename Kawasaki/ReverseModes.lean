import Kawasaki.CylinderIBP
import Kawasaki.StableModes
import Kawasaki.GibbsGap

/-! From the field martingale problem to the individual stationary
semimartingales. A zero coupling does not require a measurable Wick map. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M D s K : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

abbrev Modes := RealMode → ℝ
def coordinates (H : Cutoff ρ) (s : ℝ) (x : Little H s) (i : RealMode) := (probe i).view H s x

theorem coordinates_eq (x : Little H s) : coordinates H s x = RealMode.read (coeff H s x) :=
  funext (RealMode.view x)

theorem coordinates_cont (H : Cutoff ρ) (s : ℝ) : Continuous (coordinates H s) :=
  continuous_pi fun i => (probe i).view_cont _ _

def correction (V : WickMap H) (a d A χ : ℝ) (i : RealMode) (x : Little H (-1)) :=
  -wickScale a d A * coordinates H (-1) x i +
    wickScale a d χ * coordinates H (-(1/8)) (V x) i

def score (V : WickMap H) (a d ν A χ : ℝ) (i : RealMode) (x : Little H (-1)) :=
  coordinates H (-1) x i / weight (wickScale a d ν) i + correction V a d A χ i x

def velocity (V : WickMap H) (ν A χ : ℝ) (i : RealMode) (x : Little H (-1)) :=
  driftFunctional H (-1) (-(1/8)) ν A χ (probe i).support (probe i).z x (V x)

theorem velocity_eq (V : WickMap H) (ν A χ : ℝ) (i : RealMode) (x : Little H (-1)) :
    velocity V ν A χ i x = (-ν*rate i^2 + A*rate i) * coordinates H (-1) x i +
      χ * (-rate i * coordinates H (-(1/8)) (V x) i) := by
  simp only [velocity,driftFunctional,driftTest,coordinates,probe,Probe.view,polyPair,
    Finset.sum_singleton,linearCoeff,lapCoeff,mul_assoc,Complex.re_ofReal_mul,rate]

theorem score_eq (V : WickMap H) (ha : 0 < a) (hd : 0 < d)
    (ν A χ : ℝ) (i : RealMode) (x : Little H (-1)) :
    -2 * velocity V ν A χ i x = 1/(a*d^2)*rate i * score V a d ν A χ i x := by
  rw [velocity_eq,score,correction,RealMode.weight,div_inv_eq_mul]
  unfold wickScale
  field_simp
  ring

variable (h : StationarySolution P Y M a d ν A χ U V)
include h

omit [IsProbabilityMeasure P] in
theorem motion : Motion P (Y.state zero_lt_one) := by
  refine ⟨⟨fun t _ => Y.measurable _ _,?_,?_⟩,Y.state_cont _,Y.joint _⟩
  · intro u hu ι _ t ht ht'
    simp only [fun i => Y.state_eq zero_lt_one (ht i),fun i => Y.state_eq zero_lt_one (ht' i)]
    exact (h.reversible 1 zero_lt_one).shift u hu ι t ht ht'
  intro u hu ι _ t ht ht'
  simp only [fun i => Y.state_eq zero_lt_one (ht i),fun i => Y.state_eq zero_lt_one (ht' i)]
  exact (h.reversible 1 zero_lt_one).reverse u hu ι t ht ht'

omit [IsProbabilityMeasure P] in
theorem coord_lp (i : RealMode) :
    AllLp (P.map (Y.field zero_lt_one 0)) (fun x => coordinates H (-1) x i) :=
  (h.moments 1 zero_lt_one).polyPair measurable_id (probe i).support (probe i).z

theorem velocity_lp (i : RealMode) : Measurable (velocity V ν A χ i) ∧
    AllLp (P.map (Y.field zero_lt_one 0)) (velocity V ν A χ i) := by
  haveI := Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one 0).aemeasurable (μ := P)
  have he : velocity V ν A χ i = fun x => (-ν*rate i^2 + A*rate i)*coordinates H (-1) x i +
      χ * (-rate i * coordinates H (-(1/8)) (V x) i) := funext (velocity_eq _ _ _ _ _)
  have hm := ((probe i).view_cont H (-1)).measurable
  rw [he]
  have hx := (AllLp.const (-ν*rate i^2 + A*rate i)).mul (coord_lp h i)
  by_cases hc : χ = 0
  · simp only [hc,zero_mul,add_zero]
    exact ⟨measurable_const.mul hm,hx⟩
  have hv := (h.powers hc).2.1
  exact ⟨(measurable_const.mul hm).add (measurable_const.mul
    (measurable_const.mul (((probe i).view_cont H _).measurable.comp hv.meas))),
    hx.add ((AllLp.const χ).mul ((AllLp.const (-rate i)).mul
      (hv.moments.polyPair hv.meas (probe i).support (probe i).z)))⟩

theorem coordinate (hN : ProbeMartingales P Y.history a d N)
    (he : ∀ p, ∀ᵐ w ∂P, ∀ t, 0 ≤ t → N p t w = fieldMP Y V ν A χ p t w)
    (i : RealMode) :
    Coordinate P Y.history (Y.state zero_lt_one) (fun x => coordinates H (-1) x i)
      (velocity V ν A χ i) (N (probe i)) (1/(a*d^2)*rate i) := by
  have hb := hN.bracket 1 zero_le_one (probe i) (probe i)
  rw [RealMode.energy,if_pos rfl] at hb
  refine ⟨motion h,(Y.adapted _ 0).measurable,(probe i).view_cont _ _,?_,
    (velocity_lp h i).1,?_,hb,fun t ht => (he _).mono fun w hw => hw _ ht.1⟩
  · rw [Y.state_eq _ le_rfl]; exact (coord_lp h i).integrable
  rw [Y.state_eq _ le_rfl]; exact (velocity_lp h i).2 _ (by norm_num)

end Kawasaki.Reversal
