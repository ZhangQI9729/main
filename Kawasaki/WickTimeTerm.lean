import Kawasaki.IncrementProduct

/-! Individual summands of the time increment. The constants are uniform in the cutoff family, radius and times. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}
variable {E V : Type} [NormedAddCommGroup E] [NormedAddCommGroup V]
  {F : Ω → E} {G : Ω → V} {q j J n : ℕ} {A B C t : ℝ}

def changeTerm (H : Cutoff ρ) (C s D : ℝ) (m i : ℕ) (e : Bool) (y : ℕ → ℝ) (b : Bool) (J : ℕ) (u z : Spectrum) :=
  changeConstant H C m i * (‖Chaos.radiusPair H 1 D 1 e y b J u - Chaos.radiusPair H 1 D 1 e y b J z‖^(m-i) *
    ‖Chaos.radiusPair H (-s) D i e y b J z‖)

omit [IsProbabilityMeasure P] in
theorem changeTerm_lp (hz : Marginals P Z M D) (H : Cutoff ρ)
    (C s : ℝ) (m i : ℕ) (e : Bool) (y : ℕ → ℝ) (b : Bool) (J : ℕ) (v t : Window T) [IsFiniteMeasure P] :
    AllLp P (fun w => changeTerm H C s D m i e y b J (Z w t) (Z w v)) :=
  (AllLp.const _).mul (((all_norm ((hz.pair_power_lp H 1 1 e y b J t).sub
    (hz.pair_power_lp H 1 1 e y b J v))).npow _).mul (all_norm (hz.pair_power_lp H (-s) i e y b J v)))

theorem ModeIncrements.term (hz : Marginals P Z M D) (h : ModeIncrements P Z)
    (H : Cutoff ρ) (C : ℝ) (hs : 0 < s) (hD : 0 < D) (hT : 0 < T)
    (hp : 0 < p) (hm : m ≤ 4) {i : ℕ} (hi : i ∈ range m)
    (e : Bool) {y : ℕ → ℝ} (hy : Chaos.unitRadii y) :
    ∃ R ≥ (0:ℝ), ∀ n : ℕ, ∀ b J, J ≤ 2^(n+1) →
      ∀ v t : Window T, v.val ≤ t.val →
      (∫ w, changeTerm H C s D m i e y b J (Z w t) (Z w v) ^ (2*p) ∂P) ≤
        R*((2:ℝ)^n)^((10*m)*p)*(t.val-v.val)^p := by
  have hj : 0 < m-i := Nat.sub_pos_of_lt (mem_range.mp hi)
  obtain ⟨A,hA,h₁⟩ := h.pair_projected hz H (by positivity : 0 < (m-i)*(2*p)) e hy
  obtain ⟨B,_,h₂⟩ := hz.uniform H hD hs (by omega : i ≤ 4) (by positivity : 0 < 2*(2*p)) e hy
  refine ⟨(changeConstant H C m i)^(2*p) * (√A*√B*T^((m-i-1)*p)),
    mul_nonneg ((even_two_mul p).pow_nonneg _) (by positivity),?_⟩
  intro n b J hJ v t hvt
  simp only [changeTerm,mul_pow (changeConstant H C m i),integral_const_mul]
  rw [mul_assoc ((changeConstant H C m i)^(2*p)),mul_assoc ((changeConstant H C m i)^(2*p))]
  apply mul_le_mul_of_nonneg_left _ ((even_two_mul p).pow_nonneg _)
  exact increment_product ((hz.pair_power_lp H 1 1 e y b J t).sub (hz.pair_power_lp H 1 1 e y b J v))
    (hz.pair_power_lp H (-s) i e y b J v) hj (Nat.sub_le _ _) hA (sub_nonneg.mpr hvt)
    ((sub_le_self _ v.property.1).trans t.property.2) (one_le_pow₀ (by norm_num))
    (h₁ n b J hJ v t hvt) (h₂ b J v)

end Kawasaki.Wick

