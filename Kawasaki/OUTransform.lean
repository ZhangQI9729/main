import Kawasaki.OURecovery
import Kawasaki.LevyGaussian

/-! The stochastic convolution on a finite mesh. The exact transform
uses conditional characteristic functions, without assumptions on the
initial law. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
open JumpSystem Finset ProbabilityTheory
namespace OU
variable {q v : ℝ}

def cf (v u : ℝ) := Complex.exp (-(v:ℂ)*(u:ℂ)^2/2)

theorem cf_cont (u : ℝ) : Continuous (fun v => cf v u) := by unfold cf; fun_prop
theorem cf_mul (x y u : ℝ) : cf x u * cf y u = cf (x+y) u := by
  unfold cf; rw [← Complex.exp_add,Complex.ofReal_add]; congr 1; ring

def Transform (P : Measure W) (F : W → ℝ) (v : ℝ) :=
  ∀ u, (∫ w, charWave (u*F w) ∂P) = cf v u

theorem Transform.law (h : Transform P F v) (hm : Measurable F) (hv : 0 ≤ v) :
    P.map F = gaussianReal 0 v.toNNReal := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply_real,integral_map hm.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((u:ℂ)*x*Complex.I)) _),
    charFun_gaussianReal,Real.coe_toNNReal _ hv]
  simpa [charWave,cf,neg_div] using h u

theorem Transform.append (hf : Transform P F v) (hm : Measurable[𝓕 s] F)
    (h : LinearBracket P 𝓕 T M M q) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (r : ℝ) :
    Transform P (fun w => F w + r * inc M s t w) (v + q*(r^2*(t-s))) := by
  intro u
  have he := h.characteristic hs hst ht (charWave_cont.measurable.comp (measurable_const.mul hm))
    (G := fun w => charWave (u*F w)) (fun _ => (norm_charWave _).le) (u*r)
  simp_rw [mul_add u,← mul_assoc u r,charWave_add]
  rw [he,hf,cf,cf,← Complex.exp_add]
  push_cast
  congr 1
  ring

def partialSum (M : ℝ → W → ℝ) (y : ℕ → ℝ) (t : ℝ) (n k : ℕ) (w : W) :=
  ∑ i ∈ Finset.range k, y i * inc M (node 0 t n i) (node 0 t n (i+1)) w

variable (h : LinearBracket P 𝓕 t M M q) (ht : 0 ≤ t)
include h ht

omit [IsProbabilityMeasure P] in
theorem partial_meas (y : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    Measurable[𝓕 (node 0 t n k)] (partialSum M y t n k) := by
  have hi (i : ℕ) (hi : i ∈ Finset.range k) : Measurable[𝓕 (node 0 t n k)]
      (inc M (node 0 t n i) (node 0 t n (i+1))) := by
    have hu : i+1 ≤ k := Finset.mem_range.mp hi
    obtain ⟨hl,hm,hr⟩ := node_bounds ht (Finset.mem_range.mpr (show i < n+1 from hu.trans hk))
    exact (h.left.mart.inc_meas hl hm hr).mono (𝓕.mono (node_mono ht n hu)) le_rfl
  letI : MeasurableSpace W := 𝓕 (node 0 t n k)
  exact Finset.measurable_sum _ fun i e => measurable_const.mul (hi i e)

theorem partial_transform (y : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    Transform P (partialSum M y t n k) (q * ∑ i ∈ Finset.range k, (y i)^2*gap 0 t n) := by
  induction k with
  | zero => intro u; simp [partialSum,cf]
  | succ k ih =>
    obtain ⟨hl,hm,hr⟩ := node_bounds ht (Finset.mem_range.mpr (show k < n+1 from hk))
    have hh := (ih (by omega)).append (partial_meas h ht y n k (by omega)) h hl hm hr (y k)
    rw [node_sub] at hh
    unfold partialSum at hh ⊢
    simp only [Finset.sum_range_succ,mul_add]
    exact hh

end OU
end Kawasaki
