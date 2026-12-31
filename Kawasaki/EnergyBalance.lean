import Kawasaki.EnergyDrive

/-! Exact energy balance before sending the cutoff to infinity. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
  {b c e : ℝ → Phase} {k j r : ℝ → ℝ}

theorem Changes.sum {ι : Type} {F f : ι → ℝ → ℝ} (S : Finset ι)
    (h : ∀ i, Changes T (F i) (f i)) :
    Changes T (fun t => ∑ i ∈ S, F i t) (fun t => ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Changes.const _ _
  | insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Changes.square {F f : ℝ → ℝ} (h : Changes T F f) (ht : 0 ≤ T) (c : ℝ) :
    Changes T (fun t => F t ^ 2/c) (fun t => 2*(F t/c)*f t) := by
  have he := (h.mul h ht).scale c⁻¹
  convert he using 1 <;> funext t <;> rw [div_eq_mul_inv] <;> ring

def flux (ν A χ : ℝ) (J : ℕ) (x y f g : Rough H) (b : Phase) :=
  2*(work ν A χ J x y f g + injected J (x-y) b)

theorem flux_eq (ν A χ : ℝ) (J : ℕ) (x y f g : Rough H) (b : Phase) :
    flux ν A χ J x y f g b = ∑ i ∈ cut (2*J), 2*(project J (x-y) i/rate i) *
      slope ν A χ J i x y f g b := by
  rw [flux,work,injected,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [slope]; ring

theorem Shifted.balance (h : Shifted ν A χ T x y f g b) (ht : 0 ≤ T)
    (hx : Ready M D χ T φ x f) (hy : Ready M D χ T φ y g)
    (hb : MemLp b 2 (timeLaw T)) (J : ℕ) :
    Changes T (fun t => mSq J (x t-y t))
      (fun t => flux ν A χ J (x t) (y t) (f t) (g t) (b t)) := by
  simp_rw [flux_eq]
  exact Changes.sum (cut (2*J)) fun i => (h.mode_change hx hy hb J i).square ht (rate i)

def payment (ν χ : ℝ) (J : ℕ) (x : Rough H) :=
  ν*gradient J x + χ/2*quartic J x

theorem payment_nn (hn : 0 < ν) (hc : 0 ≤ χ) (J : ℕ) (x : Rough H) :
    0 ≤ payment ν χ J x :=
  add_nonneg (mul_nonneg hn.le (gradient_nn _ _))
    (mul_nonneg (by positivity) (quartic_nn _ _))

theorem Dual.drift (h : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hJ : 0 < J) {x y z f g : Rough H} (hx : RealAt M x) (hy : RealAt M y) (hz : RealAt M z)
    (hf : RealSpectrum (data f)) (hg : RealSpectrum (data g)) (hG : 0 ≤ G)
    (he : z = y ∨ 4 * (gradient J (x-z) + gradient J (y-z)) ≤ G)
    (A D : ℝ) (b : Phase) (k : ℝ) :
    flux ν A χ J x y f g b + payment ν χ J (x-y) ≤
      (1+2*growth C ν A χ D J z G - 2*k)*mSq J (x-y) +
      (‖b+k • loc (x-y)‖^2 + 2*residualCost C ν χ *
        (residualSq χ D J x f + residualSq χ D J y g)) := by
  rw [payment,flux]
  linarith [h.work_bound hn hc hJ hx hy hz hf hg hG he A D,injection J (x-y) b k]

end Kawasaki.Energy

