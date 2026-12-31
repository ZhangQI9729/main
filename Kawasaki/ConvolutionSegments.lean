import Kawasaki.ConvolutionChannel

/-! Normalized indicator integrals for intervals anywhere on the real line. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}

def segment (s t : ℝ) := (Ioc s t).indicator (fun _ => (1:ℝ))
def signed (t : ℝ) := segment 0 t - segment t 0

theorem segment_lp (s t : ℝ) : MemLp (segment s t) 2 volume :=
  memLp_indicator_const _ measurableSet_Ioc _ (Or.inr measure_Ioc_lt_top.ne)

theorem signed_lp (t : ℝ) : MemLp (signed t) 2 volume :=
  (segment_lp 0 t).sub (segment_lp t 0)

theorem signed_diff (hst : s ≤ t) : signed t - signed s = segment s t := by
  funext x
  simp only [signed,segment,Pi.sub_apply,Set.indicator,mem_Ioc]
  split_ifs <;> first | norm_num; done | exfalso; grind

theorem segment_sq (hst : s ≤ t) : ∫ x, segment s t x ^ 2 = t-s := by
  have he : (fun x => segment s t x ^ 2) = segment s t := by
    funext x
    by_cases hx : x ∈ Ioc s t <;> simp [segment,hx]
  rw [he,segment,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc_of_le hst,
    smul_eq_mul,mul_one]

def axis (a d : ℝ) (i : RealMode) (t : ℝ) := channel a d i (signed_lp t)
def edge (a d : ℝ) (i : RealMode) (s t : ℝ) := channel a d i (segment_lp s t)

theorem axis_diff (a d : ℝ) (i : RealMode) (hst : s ≤ t) :
    axis a d i t - axis a d i s = edge a d i s t := by
  rw [axis,axis,channel_sub,edge]
  congr 1
  exact signed_diff hst

theorem edge_norm (ha : 0 < a) (hd : 0 < d) (i : RealMode) (hst : s ≤ t) :
    ‖edge a d i s t‖^2 = t-s := by
  rw [edge,channel_norm ha hd,segment_sq hst]

theorem disjoint (a d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (he : i ≠ j ∨ Disjoint (Ioc s t) (Ioc u v)) :
    inner ℝ (edge a d i s t) (edge a d j u v) = 0 := by
  rw [edge,edge,channel_inner ha hd]
  split
  next hij =>
    have hh := Set.disjoint_left.mp (he.resolve_left (not_not.mpr hij))
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [Pi.zero_apply]
    by_cases hx : x ∈ Ioc s t
    · rw [segment,segment,indicator_of_notMem (show x ∉ Ioc u v from hh hx),mul_zero]
    rw [segment,indicator_of_notMem hx,zero_mul]
  rfl

end Kawasaki.Convolution

