import Kawasaki.EnergyEstimate

/-! One estimate against a reference solution bounds the gradient
coefficient needed when comparing two other solutions. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
  {b c e : ℝ → Phase} {k j r : ℝ → ℝ}
variable {L : ℝ}

theorem Shifted.subtract (hx : Shifted ν A χ T x z f v b) (hy : Shifted ν A χ T y z g v c)
    (hb : MemLp b 2 (timeLaw T)) (hc : MemLp c 2 (timeLaw T)) :
    Shifted ν A χ T x y f g (b-c) := by
  intro i t ht
  simp only [Pi.sub_apply,lp.coeFn_sub,mul_sub]
  rw [integral_sub ((signal_int hb i).mono_measure (time_le ht.2))
    ((signal_int hc i).mono_measure (time_le ht.2)),← hx i t ht,← hy i t ht]
  ring

theorem tilt_zero (t : ℝ) : tilt 0 t = 1 := by simp [tilt,accum]

theorem offset_zero (b : ℝ → Phase) (x y : ℝ → Rough H) : offset 0 b x y = b := by
  funext; simp [offset]

theorem accum_grad (hn : 0 < ν) (hc : 0 ≤ χ) (J : ℕ) (hx : Continuous x) (hy : Continuous y)
    (T : ℝ) : accum (fun s => gradient J (x s-y s)) T ≤ spent ν χ T J x y / ν := by
  rw [le_div_iff₀' hn,accum,← integral_const_mul]
  apply integral_mono ((time_int ((gradient_cont H J).comp (hx.sub hy)) T).const_mul _)
    (time_int ((payment_cont H J ν χ).comp (hx.sub hy)) T)
  exact fun _ => le_add_of_nonneg_right (mul_nonneg (by positivity) (quartic_nn _ _))

structure Anchor (C ν A χ M D T : ℝ) (φ : ℕ → ℕ) (z v : ℝ → Rough H) (K : ℝ) : Prop where
  dual : Dual ρ C
  hn : 0 < ν
  hc : 0 ≤ χ
  ht : 0 ≤ T
  seq : StrictMono φ
  ref : Ready M D χ T φ z v
  cap : BaseCap C ν A χ D T φ z K
  start : ‖loc (z 0)‖^2 ≤ K

structure Driven (ν A χ M D T : ℝ) (φ : ℕ → ℕ) (z v x f : ℝ → Rough H)
    (b : ℝ → Phase) (L : ℝ) : Prop where
  path : Ready M D χ T φ x f
  drive : Shifted ν A χ T x z f v b
  lp : MemLp b 2 (timeLaw T)
  start : ‖loc (x 0)‖^2 ≤ L
  cost : action T b ≤ L

theorem Estimate.mono (h : Estimate ν χ T φ x y k B) (he : B ≤ K) :
    Estimate ν χ T φ x y k K :=
  ⟨fun _ ht => (h.bound _ ht).trans he,
    fun ε hε => (h.paid ε hε).mono fun _ hn => hn.trans (add_le_add he le_rfl)⟩

def oneCost (K L : ℝ) := exp K * (3*L+2*K)
def pairCost (C ν χ K L : ℝ) :=
  K + multCost C ν χ * (8 * ((oneCost K L+1)/ν))

theorem norm_gap (p q : Phase) : ‖p-q‖^2 ≤ 2*(‖p‖^2+‖q‖^2) := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le p q) 2,sq_nonneg (‖p‖-‖q‖)]

namespace Anchor
variable (h : Anchor C ν A χ M D T φ z v K)
include h

theorem single (hx : Driven ν A χ M D T φ z v x f b L) :
    Estimate ν χ T φ x z 0 (oneCost K L) := by
  have he := h.dual.estimate h.ht h.hn h.hc h.seq hx.path h.ref h.ref hx.drive hx.lp
    (k := 0) (integrable_const _) (fun _ => le_rfl) (by rw [offset_zero]; exact hx.lp)
    (B := K) (by
      filter_upwards [h.cap] with n hn
      exact ⟨fun _ => 0,continuous_const,fun _ => le_rfl,fun _ => Or.inl rfl,hn⟩)
  apply he.mono
  rw [result,loc_sub,offset_zero,tilt_zero,one_mul,oneCost]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith [hx.start,h.start,hx.cost,norm_gap (loc (x 0)) (loc (z 0))]

theorem grad_bound (hx : Driven ν A χ M D T φ z v x f b L) :
    ∀ᶠ n in atTop,
      accum (fun s => gradient (φ n) (x s-z s)) T ≤ (oneCost K L+1)/ν :=
  ((h.single hx).paid 1 zero_lt_one).mono fun n hn =>
    (accum_grad h.hn h.hc (φ n) hx.path.cont h.ref.cont T).trans
      (div_le_div_of_nonneg_right hn h.hn.le)

end Anchor
end Kawasaki.Energy

