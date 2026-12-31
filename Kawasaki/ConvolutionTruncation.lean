import Kawasaki.ConvolutionDamping

/-! The difference of the two past kernels is exactly the integrand on the finite interval (u,t]. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate
variable {Y : ℝ → Ω → FourierL2} {u : ℝ} {k : Frequency}

def recent (a d : ℝ) (hν : 0 < ν) (u t : ℝ) (i : RealMode) : SpaceTime :=
  kernel a d hν t i - exp (-(OU.damping ν 0 i*(t-u))) • kernel a d hν u i

theorem decay_cut (r : ℝ) (hut : u ≤ t) (x : ℝ) :
    decay r t x - exp (-(r*(t-u))) * decay r u x =
    (Ioc u t).indicator (fun y => exp (r*(y-t))) x := by
  by_cases hx : x ≤ u
  · have hh : x ∉ Ioc u t := fun h => not_lt.mpr hx h.1
    rw [indicator_of_notMem hh,decay,decay,indicator_of_mem (mem_Iic.mpr (hx.trans hut)),
      indicator_of_mem (mem_Iic.mpr hx),← exp_add,sub_eq_zero]
    ring_nf
  by_cases hy : x ≤ t
  · rw [decay,decay,indicator_of_mem (mem_Iic.mpr hy),indicator_of_notMem (mt mem_Iic.mp hx),
      indicator_of_mem (show x ∈ Ioc u t from ⟨lt_of_not_ge hx,hy⟩),mul_zero,sub_zero]
  simp [decay,hx,hy]

theorem recent_eq (a d : ℝ) (hν : 0 < ν) (hut : u ≤ t) (i : RealMode) :
    ∀ᵐ z ∂spaceTimeMeasure, recent a d hν u t i z =
      driver a d i ((Ioc u t).indicator (fun y => exp (OU.damping ν 0 i*(y-t)))) z := by
  let x := kernel a d hν t i
  let y := kernel a d hν u i
  let c := exp (-(OU.damping ν 0 i*(t-u)))
  filter_upwards [Lp.coeFn_sub x (c • y),Lp.coeFn_smul c y,
    (driver_lp a d i (decay_lp (positive hν i) t)).coeFn_toLp,
    (driver_lp a d i (decay_lp (positive hν i) u)).coeFn_toLp] with z hz hx ht hu
  change (x - c • y : SpaceTime) z = _
  rw [hz,Pi.sub_apply,hx,Pi.smul_apply,smul_eq_mul]
  unfold x y kernel source
  rw [ht,hu,driver,driver,driver,← decay_cut _ hut]
  unfold c
  ring

omit [IsProbabilityMeasure P] in
theorem recent_process (ξ : Isonormal P SpaceTime) (a d : ℝ) (hν : 0 < ν) (u t : ℝ) :
    ∀ᵐ w ∂P, ∀ i, ξ.action (recent a d hν u t i) w = process ξ a d hν t w i -
      exp (-(OU.damping ν 0 i*(t-u))) * process ξ a d hν u w i := by
  apply ae_all_iff.mpr
  intro i
  let c := exp (-(OU.damping ν 0 i*(t-u)))
  let x := ξ.action (kernel a d hν t i)
  let y := ξ.action (kernel a d hν u i)
  filter_upwards [Lp.coeFn_sub x (c • y),Lp.coeFn_smul c y] with w hx hy
  rw [recent,map_sub,map_smul,hx,Pi.sub_apply,hy,Pi.smul_apply,smul_eq_mul]
  rfl

end Kawasaki.Convolution

