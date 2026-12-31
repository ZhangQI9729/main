import Kawasaki.WickField

/-! Finite moments of every order. Closure under the operations
needed for the trigonometric Wick polynomials. -/
open MeasureTheory Finset Filter
open scoped ENNReal
noncomputable section
namespace Kawasaki
variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure Ω} {f g : Ω → E}

def AllLp (μ : Measure Ω) (f : Ω → E) := ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ

namespace AllLp

theorem const [IsFiniteMeasure μ] (c : E) : AllLp μ (fun _ => c) :=
  fun _ _ => memLp_const _

theorem add (hf : AllLp μ f) (hg : AllLp μ g) : AllLp μ (fun x => f x + g x) :=
  fun p hp => (hf p hp).add (hg p hp)

theorem sub (hf : AllLp μ f) (hg : AllLp μ g) : AllLp μ (fun x => f x - g x) :=
  fun p hp => (hf p hp).sub (hg p hp)

theorem finset {ι : Type*} {u : ι → Ω → E} (s : Finset ι) (hu : ∀ i ∈ s, AllLp μ (u i)) :
    AllLp μ (fun x => ∑ i ∈ s, u i x) :=
  fun p hp => memLp_finset_sum _ (fun i hi => hu i hi p hp)

theorem mono {g : Ω → F} (hf : AllLp μ f) (hg : AEStronglyMeasurable g μ)
    {C : ℝ} (h : ∀ x, ‖g x‖ ≤ C*‖f x‖) : AllLp μ g :=
  fun p hp => (hf p hp).of_le_mul hg (Eventually.of_forall h)

theorem of_pow [IsFiniteMeasure μ] (hf : AEStronglyMeasurable f μ)
    (hi : ∀ j : ℕ, Integrable (fun x => ‖f x‖^j) μ) : AllLp μ f := by
  intro p hp
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hp
  have h0 := (zero_le p).trans_lt hn
  apply MemLp.mono_exponent _ hn.le
  rw [← integrable_norm_rpow_iff hf h0.ne' (by finiteness),ENNReal.toReal_natCast]
  simpa only [Real.rpow_natCast] using hi n

theorem norm_rpow [IsFiniteMeasure μ] (hf : AllLp μ f) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x => ‖f x‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal hp] using
    (hf (ENNReal.ofReal p) ENNReal.ofReal_ne_top).integrable_norm_rpow'

theorem integrable (hf : AllLp μ f) : Integrable f μ :=
  memLp_one_iff_integrable.mp (hf 1 ENNReal.one_ne_top)

private theorem doubled (p : ℝ≥0∞) : (2*p).HolderTriple (2*p) p := by
  constructor
  rw [ENNReal.mul_inv (Or.inl (by norm_num : (2:ℝ≥0∞) ≠ 0)) (Or.inl (by finiteness)),
    ← two_mul,← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_mul]

variable {R : Type*} [NormedRing R]

theorem mul {u v : Ω → R} (hu : AllLp μ u) (hv : AllLp μ v) :
    AllLp μ (fun x => u x * v x) := by
  intro p hp
  haveI := doubled p
  exact (hv (2*p) (by finiteness)).mul (hu (2*p) (by finiteness))

theorem smul [MulActionWithZero R E] [IsBoundedSMul R E] {u : Ω → R}
    (hu : AllLp μ u) (hf : AllLp μ f) : AllLp μ (fun x => u x • f x) := by
  intro p hp
  haveI := doubled p
  exact (hf (2*p) (by finiteness)).smul (hu (2*p) (by finiteness))

end AllLp
end Kawasaki
