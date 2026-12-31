import Kawasaki.WeightedPowers

/-! Summation of a fixed moment of the dyadic blocks. This transfer
will be used first for the forcing and then for the response. -/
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

omit [IsProbabilityMeasure P] in
theorem gridHSq_upper (H : Cutoff ρ) (hp : 0 < p) (ht : 2*s < t)
    (hL : 0 ≤ L) {F : State N → Grid N → ℝ}
    (he : ∀ j ∈ gridLevels N, Upper P
      (fun w => (dyadicWeight t j * gridL2Sq (gridBlock ρ j (cx (F w))))^p) L) :
    Upper P (fun w => gridHSq s (cx (F w))^p)
      ((2*sobConstant^|s|)^p*((∑' j, dyadicWeight (2*s-t) j)^p*L)) := by
  have hc := sobConstant_pos
  have hs := weight_summable (sub_neg.mpr ht)
  have hu := upper_weighted hp (fun _ _ => (Kawasaki.weight_pos (2*s-t) _).le)
    (hs.sum_le_tsum (gridLevels N) (fun i _ => (Kawasaki.weight_pos _ _).le)) hL
    (fun j _ w => mul_nonneg (Kawasaki.weight_pos t j).le (gridL2_nonneg _)) he
  apply (hu.scale (by positivity : (0:ℝ) ≤ (2*sobConstant^|s|)^p)).mono _ le_rfl
  refine ae_of_all _ fun w => ?_
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (gridHSq_nonneg _ _) (H.grid_sobolev s (cx (F w))).1 p).trans_eq
  simp only [blockHSq,← mul_assoc,← weight_add,sub_add_cancel]

namespace Ensemble
variable (S : Ensemble)

def AtOrder (p : ℕ) (F : ∀ n, State (S.size n) → ℝ) :=
  ∃ A, 0 < A ∧ ∀ᶠ n in atTop, Upper (S.P n) (fun w => |F n w|^p) A

def BandOrder (ρ : Plane → ℝ) (t : ℝ) (p : ℕ) (F : ∀ n, State (S.size n) → Grid (S.size n) → ℝ) :=
  ∃ A, 0 < A ∧ ∀ᶠ n in atTop, ∀ j ∈ gridLevels (S.size n),
    Upper (S.P n) (fun w => (dyadicWeight t j * gridL2Sq (gridBlock ρ j (cx (F n w))))^p) A

variable {S} {F : ∀ n, State (S.size n) → Grid (S.size n) → ℝ}
  {f g : ∀ n, State (S.size n) → ℝ}

theorem BandOrder.sob (h : S.BandOrder ρ t p F) (H : Cutoff ρ)
    (hp : 0 < p) (ht : 2*s < t) :
    S.AtOrder p (fun n w => gridHSq s (cx (F n w))) := by
  obtain ⟨L,hL,he⟩ := h
  have hc := sobConstant_pos
  have hW := weight_tsum_pos (sub_neg.mpr ht)
  refine ⟨(2*sobConstant^|s|)^p*((∑' j, dyadicWeight (2*s-t) j)^p*L),by positivity,?_⟩
  filter_upwards [he] with n hn
  simp only [abs_of_nonneg (gridHSq_nonneg _ _)]
  exact gridHSq_upper H hp ht hL.le hn

theorem AtOrder.mono (h : S.AtOrder p f) (he : ∀ᶠ n in atTop, ∀ᵐ w ∂S.P n, |g n w| ≤ |f n w|) :
    S.AtOrder p g := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,he] with n hu hv
  exact hu.mono (hv.mono fun _ hw => pow_le_pow_left₀ (abs_nonneg _) hw p) le_rfl

theorem AtOrder.add (h : S.AtOrder p f) (k : S.AtOrder p g) :
    S.AtOrder p (fun n w => f n w + g n w) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨2^p*(A+B),by positivity,?_⟩
  filter_upwards [ha,hb] with n hu hv using hu.add_pow hv

theorem AtOrder.mul (h : S.AtOrder (2*p) f) (k : S.AtOrder (2*p) g) :
    S.AtOrder p (fun n w => f n w * g n w) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨1*A+1⁻¹*B,by positivity,?_⟩
  filter_upwards [ha,hb] with n hu hv using hu.mul_pow hv one_pos

theorem AtOrder.scale (h : S.AtOrder p f) (C : ℝ) :
    S.AtOrder p (fun n w => C*f n w) := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨|C|^p*A+1,by positivity,?_⟩
  filter_upwards [ha] with n hu
  simp only [abs_mul,mul_pow]
  exact (hu.scale (by positivity)).increase (le_add_of_nonneg_right zero_le_one)

end Ensemble
end Kawasaki.Auxiliary
