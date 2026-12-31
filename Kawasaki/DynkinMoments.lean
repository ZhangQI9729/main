import Kawasaki.SubsequenceMP
import Kawasaki.LyonsZheng

/-! Fourth moment bounds and deterministic bracket estimates for
finite jump systems. The initial law is unrestricted. -/
open MeasureTheory Filter Finset Real
open scoped Topology
noncomputable section
namespace Kawasaki
open JumpSystem

theorem JumpSystem.cross_bound {S B : Type} [Fintype S] [Fintype B] (J : JumpSystem S B)
    (f g : S → ℝ) (x : S) :
    |J.bracket f g x| ≤ J.bracket f f x + J.bracket g g x := by
  rw [bracket,bracket,bracket,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc,mul_assoc,mul_assoc,← mul_add,abs_mul,abs_of_nonneg (J.nonneg _ _)]
  apply mul_le_mul_of_nonneg_left _ (J.nonneg _ _)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg ((f (J.dest x i)-f x)+(g (J.dest x i)-g x))],
    by nlinarith [sq_nonneg ((f (J.dest x i)-f x)-(g (J.dest x i)-g x))]⟩

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {S B : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Fintype (B n)]
    {J : ∀ n, JumpSystem (S n) (B n)} {ℓ : ∀ n, (J n).Schedule}
    {X : ∀ n, ℝ → Ω n → S n} (hx : ∀ n, Chain (ℓ n) (μ n) (X n))
    {f g : ∀ n, S n → ℝ} {V U t : ℝ}
include hx

theorem bounded_bracket (ht : 0 ≤ t)
    (hf : ∀ᶠ n in atTop, ∀ x, (J n).bracket (f n) (f n) x ≤ V)
    (hg : ∀ᶠ n in atTop, ∀ x, (J n).bracket (g n) (g n) x ≤ U) :
    SecondBound μ (fun n => bracketArray J X f g n t) := by
  apply SecondBound.bounded (C := (V+U)*|t-0|) (fun n =>
    ((hx n).compensator_adapted (f n) (g n) 0 t).measurable.mono ((hx n).past.le t) le_rfl)
  filter_upwards [hf,hg] with n hn hn'
  apply ae_of_all
  intro w
  change |(J n).compensator (X n) (f n) (g n) 0 t w| ≤ _
  rw [compensator,max_eq_right ht,occupation,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r _
  rw [Real.norm_eq_abs]
  exact ((J n).cross_bound _ _ _).trans (add_le_add (hn _) (hn' _))

theorem dynkin_fourth [∀ n, Nonempty (S n)] (hr : ∀ n, (ℓ n).Runs 0)
    (ht : 0 ≤ t) (hv : 0 ≤ V)
    (hf : ∀ᶠ n in atTop, ∀ x, (J n).bracket (f n) (f n) x ≤ V ∧
      ∀ i, |f n ((J n).dest x i)-f n x| ≤ 1) :
    FourthBound μ (fun n => dynkinArray J X f n t) := by
  have hp : (2:ℝ) ≤ 4 := by norm_num
  apply second_of_dom (B := maximalCost 4 * (((t-0)*V)^((4:ℝ)/2) + (t-0)*V*1^((4:ℝ)-2)))
    (fun n => (((hx n).dynkin_adapted (f n) 0 t).measurable.mono ((hx n).past.le t) le_rfl).pow_const 2)
  filter_upwards [hf] with n hn
  refine ⟨_,(hx n).dynkin_peak_int (f n) (hr n) ht hp,
    (hx n).martmax (f n) (hr n) ht hp hv zero_le_one (ae_of_all _ fun _ _ _ => hn _),
    ae_of_all _ fun w => ?_⟩
  have he := ((hx n).dynkin_regular (f n) 0 t).le_peak (show t ∈ Set.Icc 0 t from ⟨ht,le_rfl⟩) w
  have hi := Real.rpow_le_rpow (abs_nonneg _) he (by norm_num : (0:ℝ) ≤ 4)
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,show (4:ℕ) = 2*2 from rfl,
    pow_mul,sq_abs] at hi
  exact hi

end Kawasaki
