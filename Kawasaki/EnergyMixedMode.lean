import Kawasaki.EnergyMixedGap

/-! A Fourier definition of the weak product of two projected factors with an arbitrary distribution. -/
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
variable {a d : ℝ} {φ₁ : ℕ → ℕ}

def projectedField (ρ : Plane → ℝ) (M : ℝ) (J : ℕ) (p : Phase) :=
  lowPass ρ J (spectrum M p)

def mixedAt (ρ : Plane → ℝ) (M L : ℝ) (J : ℕ) (i : RealMode) (p q : Phase) (u : Spectrum) :=
  read (fun k => ∑ l ∈ freqBox (2*J + 2*J),
    fourierT (projectedField ρ M J p * projectedField ρ L J q) l * u (k-l)) i

theorem projected_covers (ρ : Plane → ℝ) (M : ℝ) (J : ℕ) (p : Phase) :
    covers (freqBox (2*J)) (fourierT (projectedField ρ M J p)) := by
  simpa only [mul_one] using cutoffWick_support ρ 1 J 0 (spectrum M p)

theorem mixedAt_test (ρ : Plane → ℝ) (M L : ℝ) (J : ℕ) (i : RealMode) (p q : Phase)
    (F : C(Torus,ℂ)) : mixedAt ρ M L J i p q (fourierT F) =
    read (fourierT (projectedField ρ M J p * projectedField ρ L J q * F)) i := by
  unfold mixedAt
  have h := (projected_covers ρ M J p).mul (projected_covers ρ L J q)
  exact congrArg (fun u => read u i) (funext fun k => (fourierT_mul_finite h F k).symm)

theorem projected_cont (ρ : Plane → ℝ) (M : ℝ) (J : ℕ) :
    Continuous (projectedField ρ M J) := by
  have hc : Continuous (cutSpectrum ρ J) :=
    continuous_pi fun _ => continuous_const.mul (continuous_apply _)
  exact (trigSum_cont _).comp (hc.comp (spectrum_cont M))

theorem mixedAt_cont {E : Type} [TopologicalSpace E] {P Q : E → Phase} {U : E → Spectrum}
    (hp : Continuous P) (hq : Continuous Q) (hu : Continuous U)
    (ρ : Plane → ℝ) (M L : ℝ) (J : ℕ) (i : RealMode) :
    Continuous (fun t => mixedAt ρ M L J i (P t) (Q t) (U t)) := by
  apply (read_cont i).comp
  refine continuous_pi fun k => continuous_finset_sum _ (fun l _ => ?_)
  exact ((fourierT_cont l).comp (((projected_cont ρ M J).comp hp).mul
    ((projected_cont ρ L J).comp hq))).mul ((continuous_apply _).comp hu)

theorem mixedAt_sub (ρ : Plane → ℝ) (M L : ℝ) (J : ℕ) (i : RealMode) (p q : Phase)
    (u v : Spectrum) : mixedAt ρ M L J i p q (u-v) =
    mixedAt ρ M L J i p q u - mixedAt ρ M L J i p q v := by
  simp only [mixedAt,RealMode.read,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,Complex.sub_re]

end Kawasaki.Energy

