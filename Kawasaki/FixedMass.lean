import Kawasaki.StationaryLimit

/-! Inheritance of the exact zero Fourier mode and reality. -/
open MeasureTheory Filter Finset
open scoped Topology ComplexConjugate
noncomputable section
namespace Kawasaki

theorem WeakArray.constraint {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {I : ℕ → Type*} [∀ n, Fintype (I n)] {w : ∀ n, I n → ℝ}
    {U : ∀ n, I n → E} {μ : Measure E} [IsFiniteMeasure μ]
    (h : WeakArray w U μ) (hw : ∀ n x, 0 ≤ w n x)
    (h1 : ∀ n, ∑ x, w n x ≤ 1) {f : E → ℂ} (hf : Continuous f)
    {b : ℕ → ℂ} {c : ℂ} (hb : Tendsto b atTop (𝓝 c))
    (he : ∀ n x, w n x ≠ 0 → f (U n x) = b n) :
    ∀ᵐ x ∂μ, f x = c := by
  let g (x : E) := ‖f x - c‖
  have hg : Continuous g := (hf.sub continuous_const).norm
  have hp : ∀ x, 0 ≤ g x := fun _ => norm_nonneg _
  have hu (ε : ℝ) (hε : 0 < ε) : Integrable g μ ∧ (∫ x, g x ∂μ) ≤ ε := by
    apply h.moment hw hg hp
    filter_upwards [Metric.tendsto_nhds.mp hb ε hε] with n hn
    rw [dist_eq_norm] at hn
    calc
      _ = (∑ x, w n x) * ‖b n - c‖ := by
        rw [sum_mul]; apply sum_congr rfl
        intro x _
        by_cases hx : w n x = 0
        · simp [hx]
        simp only [g,he n x hx]
      _ ≤ ε := (mul_le_of_le_one_left (norm_nonneg _) (h1 n)).trans hn.le
  have hz : ∫ x, g x ∂μ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (integral_nonneg hp)
    simpa only [zero_add] using (hu ε hε).2
  exact ((integral_eq_zero_iff_of_nonneg hp (hu 1 zero_lt_one).1).mp hz).mono
    fun _ hx => sub_eq_zero.mp (norm_eq_zero.mp hx)

variable {ρ : Plane → ℝ} {h : Cutoff ρ} {s d b : ℝ} {N : ℕ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {β : ℕ → ℝ} {m : ℕ → ℤ} {μ : Measure (Little h s)} [IsFiniteMeasure μ]

def sectorMass (N : ℕ) (m : ℤ) (d b : ℝ) : ℝ :=
  m / (Fintype.card (Grid N) * amplitude d b (mesh N))

theorem grid_zero (K : Kac (Grid N)) (σ : Config (Grid N)) :
    coeff h s (extendField h s (K.gridX d b σ)) 0 = sectorMass N (mag σ) d b := by
  have hk : (0 : Frequency) ∈ freqBox N := by simp [mem_freqBox,InBox]
  have hi : index N 0 = 0 := by ext <;> simp [index]
  rw [extendField_coeff,if_pos hk,hi]
  simp only [dft,rawFT,mode_zero_left,map_one,mul_one,sectorMass,Kac.gridX,Kac.rescaled,
    ← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div,K.rescaled_mean]

namespace GridLimit
variable (hl : GridLimit h size K β m d b s μ)
include hl

theorem mass {M : ℝ} (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M)) :
    ∀ᵐ x ∂μ, coeff h s x 0 = (M:ℂ) := by
  apply WeakArray.constraint hl (fun n => (K n).gibbs_nonneg _ _)
    (fun n => (K n).gibbs_sum_le _ _) (coeff_cont _ _ 0) (Complex.continuous_ofReal.continuousAt.tendsto.comp hm)
  intro n σ hσ
  have he : mag σ = m n := by
    by_contra hne
    exact hσ (by simp [Kac.gibbs,Kac.weight,hne])
  rw [grid_zero,he]
  rfl

theorem real : ∀ᵐ x ∂μ, RealSpectrum (coeff h s x) := by
  apply ae_all_iff.mpr
  intro k
  have hc : Continuous (fun x => coeff h s x (-k) - conj (coeff h s x k)) :=
    (coeff_cont _ _ _).sub (Complex.continuous_conj.comp (coeff_cont _ _ _))
  have hz := WeakArray.constraint hl (fun n => (K n).gibbs_nonneg _ _)
    (fun n => (K n).gibbs_sum_le _ _) hc (tendsto_const_nhds (x := (0 : ℂ))) (by
      intro n σ _
      rw [extendField,coeff_finite h s (extension_covers _),extension_real _ k,sub_self])
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

end GridLimit
end Kawasaki

