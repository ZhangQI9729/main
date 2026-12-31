import Kawasaki.AnnulusMove

/-! e:size implies exactly the L² and L⁴ bounds used by exchange integration by parts. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
open Kac
variable {N : ℕ} {k : Kac (Grid N)} {P : Grid N → ℝ} {β γ u p a L ζ : ℝ}
  {W f : Config (Grid N) → ℝ} {m : ℤ} {j : ℕ}

def multiplierMax (F : Grid N → Config (Grid N) → ℝ) (σ : Config (Grid N)) :=
  univ.sup' univ_nonempty (fun x => |F x σ|)

def exchangeMax (F : Grid N → Config (Grid N) → ℝ) (P : Grid N → ℝ) (σ : Config (Grid N)) :=
  univ.sup' univ_nonempty (fun e : Grid N × Grid N =>
    if P e.2 ≠ 0 then |F e.1 (exch e.1 (e.1+e.2) σ) - F e.1 σ| else 0)

def multiplierSize (k : Kac (Grid N)) (β : ℝ) (m : ℤ) (P : Grid N → ℝ)
    (F : Grid N → Config (Grid N) → ℝ) (L p : ℝ) :=
  gibbsLp k β m p (multiplierMax F) + L^2 * gibbsLp k β m p (exchangeMax F P)

theorem gibbsLp_nonneg (k : Kac (Grid N)) (β : ℝ) (m : ℤ) (p : ℝ)
    (f : Config (Grid N) → ℝ) : 0 ≤ gibbsLp k β m p f :=
  rpow_nonneg (sum_nonneg fun _ _ => mul_nonneg (k.gibbs_nonneg _ _ _) (by positivity)) _

theorem gibbsLp_two (k : Kac (Grid N)) (β : ℝ) (m : ℤ) (f : Config (Grid N) → ℝ) :
    gibbsLp k β m 2 f = rms (k.gibbs β m) f := by
  simp only [gibbsLp,rms,rpow_two,sq_abs,sqrt_eq_rpow,one_div]

theorem gibbsLp_four (k : Kac (Grid N)) (β : ℝ) (m : ℤ) (f : Config (Grid N) → ℝ) :
    gibbsLp k β m 4 f ^ 2 = rms (k.gibbs β m) (fun σ => f σ ^ 2) := by
  have hh : 0 ≤ ∑ σ, k.gibbs β m σ * |f σ|^(4:ℝ) :=
    sum_nonneg fun _ _ => mul_nonneg (k.gibbs_nonneg _ _ _) (by positivity)
  rw [gibbsLp,← rpow_mul_natCast hh,rms,sqrt_eq_rpow,show (4:ℝ)⁻¹ * ↑(2:ℕ) = 1/2 by norm_num]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,rpow_natCast,← pow_mul,
    show 4 = 2*2 from rfl,pow_mul (|f σ|),sq_abs,pow_mul]

end Kawasaki

