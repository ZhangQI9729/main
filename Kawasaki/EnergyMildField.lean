import Kawasaki.EnergyMildMode

/-! Reconstruction of the exact Fourier identity after subtracting the linear stochastic convolution. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}

variable {ht : 0 ≤ T} {w : Noise T} {X Y Z : Trajectory T} {p : Phase} {q : Frequency}
  {b : ℝ} {U F L : ℝ → ℝ}

def loadField (χ A : ℝ) (x f : ℝ → Rough H) (t : ℝ) := body χ A (x t) (f t)

def loadSize (χ A : ℝ) (x f : ℝ → Rough H) (t : ℝ) := |χ| * ‖f t‖ + |A| * ‖x t‖

theorem Ready.load_int (h : Ready M D χ T φ x f) (A : ℝ) (q : Frequency) :
    Integrable (fun t => loadField χ A x f t q) (timeLaw T) :=
  ((coeff_int h.cube q).const_mul (χ:ℂ)).sub
    ((coeff_int (time_cont_lp h.cont.continuousOn T) q).const_mul (A:ℂ))

theorem Ready.load_lp (h : Ready M D χ T φ x f) (A : ℝ) :
    MemLp (loadSize χ A x f) 8 (timeLaw T) :=
  (h.cube.norm.const_mul |χ|).add ((show MemLp x 8 (timeLaw T) from
    time_cont_lp h.cont.continuousOn T).norm.const_mul |A|)

theorem load_bound (χ A : ℝ) (x f : ℝ → Rough H) (t : ℝ) :
    BesovBound ρ roughOrder (loadField χ A x f t) (loadSize χ A x f t) :=
  (scale_bound (little_bound H roughOrder (f t)) χ).sub
    (scale_bound (little_bound H roughOrder (x t)) A)

theorem heat_real {z : Spectrum} (hz : RealSpectrum z) (s : ℝ) :
    RealSpectrum (heat 0 s z) := by
  intro k
  rw [heat,heat,omega_neg,hz,map_mul,Complex.conj_ofReal]

theorem heat_mode (z : Spectrum) (ν t : ℝ) (i : RealMode) :
    read (heat 0 (ν*t) z) i = exp (-(ν*rate i^2)*t) * read z i := by
  rw [RealMode.read,heat,omega_neg,pow_zero,one_mul,mul_left_comm,Complex.re_ofReal_mul]
  rw [show -(omega i.1.val)^2 * (ν*t) = -(ν*rate i^2)*t by unfold rate; ring]
  rfl

theorem SameIncrements.mild (h : SameIncrements ν A χ T x y f)
    (hx : Ready M D χ T φ x f) (hy : Ready M D 0 T φ y 0)
    (hn : 0 < ν) (hs : t ∈ Icc 0 T) :
    data (x t-y t) = heat 0 (ν*t) (data (x 0-y 0)) + convolution ν t (loadField χ A x f) := by
  have hr (s) (he : s ∈ Icc 0 T) : RealAt 0 (x s-y s) := by
    obtain ⟨hx',hu⟩ := hx.mass _ he
    obtain ⟨hy',hv⟩ := hy.mass _ he
    rw [RealAt,data_sub,data,data,Pi.sub_apply,hx',hy',sub_self,Complex.ofReal_zero]
    exact ⟨rfl,real_sub hu hv⟩
  have hr0 := hr 0 (left_mem_Icc.mpr (hs.1.trans hs.2))
  have hf : ∀ᵐ r ∂timeLaw t, RealSpectrum (loadField χ A x f r) := by
    filter_upwards [hx.real.filter_mono (ae_mono (time_le hs.2)),
      ae_restrict_mem measurableSet_Ioc] with r he ha
    exact real_body (hx.mass r (Icc_subset_Icc_right hs.2 (Ioc_subset_Icc_self ha))).2 he χ A
  rw [add_comm,← sub_eq_iff_eq_add]
  have hh := real_sub (hr t hs).2 (heat_real hr0.2 (ν*t))
  refine (assemble_read hh).symm.trans ?_
  rw [← assemble_read (convolution_real hf ν)]
  congr 1
  · rw [Pi.sub_apply,heat,(hr t hs).1,hr0.1,Complex.ofReal_zero,mul_zero,sub_zero,
      convolution_zero]
  funext i
  rw [read_sub,h.mild_mode hx hy hs i,heat_mode,
    convolution_read hn.le (fun k => (hx.load_int A k).mono_measure (time_le hs.2))]
  unfold loadField timeLaw
  ring

end Kawasaki.Energy

