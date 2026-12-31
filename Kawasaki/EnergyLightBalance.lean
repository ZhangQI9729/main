import Kawasaki.EnergyModeChange

/-! Exact balance for the smoothed squared distance. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}

def cubeWork (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M χ : ℝ) (φ : ℕ → ℕ)
    (m : ℕ) (X Y : Trajectory T) (t : ℝ) :=
  -2*χ*∑ i ∈ cut (2*m), component ρ m (unfoldPath ht (X-Y) t) i *
    cubeDiff ht ρ D M χ φ i X Y t

theorem Solves.light_rate (hx : Solves ht ρ M D ν A χ φ p w X)
    (hy : Solves ht ρ M D ν A χ φ q w Y) (m : ℕ) (i : RealMode) :
    Changes T (fun t => filterMode ρ m i*((unfoldPath ht (X-Y) t) i)^2)
      (fun t => 2*(component ρ m (unfoldPath ht (X-Y) t) i/rate i)*
        modeRate ht ρ D M ν A χ φ X Y i t) := by
  have he := ((hx.mode_rate hy i).square ht (rate i)).scale (filterMode ρ m i)
  convert he using 1
  · funext t
    rw [amplitudes,mul_pow,sq_sqrt (rate_pos i).le,mul_div_cancel_left₀ _ (rate_pos i).ne']
  funext t
  rw [component,row,spectrum_read]; ring

theorem Solves.light_balance (hx : Solves ht ρ M D ν A χ φ p w X)
    (hy : Solves ht ρ M D ν A χ φ q w Y) (m : ℕ) :
    Changes T (fun t => light ρ m (unfoldPath ht (X-Y) t))
      (fun t => linearWork ρ ν A m (unfoldPath ht (X-Y) t)+
        cubeWork ht ρ D M χ φ m X Y t) := by
  have he := Changes.sum (cut (2*m)) (hx.light_rate hy m)
  convert he using 1
  funext t
  rw [linearWork,cubeWork,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [modeRate]
  have hi := rate_pos i
  field_simp
  ring

theorem Solves.zero_light (hx : Solves ht ρ M D ν A χ φ p w X)
    (hy : Solves ht ρ M D ν A χ φ p w Y) (m : ℕ) :
    light ρ m (unfoldPath ht (X-Y) 0) = 0 := by
  rw [unfold_sub,unfold_at ht X (left_mem_Icc.mpr ht),unfold_at ht Y (left_mem_Icc.mpr ht),
    hx.start,hy.start,sub_self]
  simp [light]

end Kawasaki.Energy

