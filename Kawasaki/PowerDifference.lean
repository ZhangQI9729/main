import Kawasaki.BandMoment

/-! A joint space and probability estimate for differences of
ordinary powers of the continuous component. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
variable {u v b L : ℝ}

theorem av_max (f : Grid N → ℝ) (v : Grid N) (p : ℕ) :
    av (fun x => (max |f (x+v)| |f x|)^p) ≤ 2*momentGrid f p := by
  have he (x) : (max |f (x+v)| |f x|)^p ≤ |f (x+v)|^p + |f x|^p := by
    rcases max_choice |f (x+v)| |f x| with h|h <;> rw [h] <;> simp
  apply (av_mono he).trans
  rw [av_add,av_shift (fun i => |f i|^p),momentGrid,two_mul]

theorem difference_cauchy (f : Grid N → ℝ) (v : Grid N) (p q : ℕ) :
    (momentGrid (deltaGrid v (f^q)) (2*p))^2 ≤
      ((q:ℝ)^(2*p)) ^ (2:ℕ) *
        (momentGrid (deltaGrid v f) (4*p)*(2*momentGrid f ((q-1)*(4*p)))) := by
  let X (x : Grid N) := |f (x+v)-f x|^(2*p)
  let Y (x : Grid N) := (max |f (x+v)| |f x|)^((q-1)*(2*p))
  have he : momentGrid (deltaGrid v (f^q)) (2*p) ≤ (q:ℝ)^(2*p)*av (fun x => X x*Y x) := by
    rw [momentGrid,← av_mul]
    apply av_mono
    intro x
    simp only [deltaGrid,Pi.pow_apply]
    apply (pow_le_pow_left₀ (abs_nonneg _) (abs_pow_sub_pow_le _ _ _) (2*p)).trans
    rw [mul_pow,mul_pow,← pow_mul]
    unfold X Y
    exact le_of_eq (by ring)
  have hx : av (fun x => X x^2) = momentGrid (deltaGrid v f) (4*p) := by
    simp only [X,momentGrid,deltaGrid,← pow_mul,show 2*p*2 = 4*p by omega]
  have hy : av (fun x => Y x^2) ≤ 2*momentGrid f ((q-1)*(4*p)) := by
    simp only [Y,← pow_mul,mul_assoc,show 2*p*2 = 4*p by omega]
    convert av_max f v ((q-1)*(4*p)) using 1
  apply (pow_le_pow_left₀ (moment_nonneg _ _) he 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (av_cauchy X Y).trans
  rw [hx]
  exact mul_le_mul_of_nonneg_left hy (moment_nonneg _ _)

theorem Shifts.power_diff (h : Shifts K Q (4*p) L) (hQ : 0 < Q)
    (hL : 0 < L) (hp : 0 < p) (y : Grid N → ℝ) (v : Grid N) (q : ℕ) :
    momentGrid (deltaGrid v (y^q)) (2*p) ≤
      ((q:ℝ)^(2*p)*‖gridPoint v‖^(1/2:ℝ)) *
        (L*total K Q (4*p) y + 2*momentGrid y ((q-1)*(4*p))) := by
  have hd := diss_nonneg K hQ (by exact even_iff_two_dvd.mpr ⟨2*p,by omega⟩ : Even (4*p))
    (by omega) y
  have ht : diss K Q (4*p) y ≤ total K Q (4*p) y := by
    unfold total; linarith [moment_nonneg y (4*p+2)]
  have hx := hd.trans ht
  have hy := moment_nonneg y ((q-1)*(4*p))
  apply le_of_sq_le_sq _ (by positivity)
  apply (difference_cauchy y v p q).trans
  rw [mul_pow (_*‖gridPoint v‖^(1/2:ℝ)),mul_pow ((q:ℝ)^(2*p)),← Real.sqrt_eq_rpow,Real.sq_sqrt (norm_nonneg _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_right ((h y v).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)).trans
  let a := L*total K Q (4*p) y
  let b := 2*momentGrid y ((q-1)*(4*p))
  have hg : a*b ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (norm_nonneg (gridPoint v)))
  unfold a b; exact le_of_eq (by ring)

end Kawasaki.Auxiliary
