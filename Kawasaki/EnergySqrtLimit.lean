import Kawasaki.EnergyFiniteRemainder

/-! The product of a uniformly L²-bounded family and a vanishing L² error. -/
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

theorem sqrt_limit {F G : ℕ → ℝ → ℝ}
    (hf : ∀ i, Continuous (F i)) (hg : ∀ i, Continuous (G i))
    (hf' : ∀ i s, 0 ≤ F i s) (hg' : ∀ i s, 0 ≤ G i s)
    (h : ∀ᶠ i in atTop, (∫ t, F i t ∂timeLaw T) ≤ K)
    (h' : Tendsto (fun i => ∫ t, G i t ∂timeLaw T) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t, √(F i t)*√(G i t) ∂timeLaw T) atTop (𝓝 0) := by
  have he := h'.sqrt.const_mul √K
  rw [sqrt_zero,mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity) ?_
  filter_upwards [h] with i hi
  have hp (t) : 0 ≤ √(F i t)*√(G i t) := by positivity
  have hh := sqrt_cauchy (hf i) (hg i) ((hf i).sqrt.mul (hg i).sqrt) (hf' i) (hg' i)
    (K := 1) (ae_of_all _ fun t => (abs_of_nonneg (hp t)).le.trans_eq (one_mul _).symm)
    zero_le_one hi le_rfl
  simpa only [Pi.mul_apply,abs_of_nonneg (hp _),one_mul] using hh

theorem mixed_cont (ht : 0 ≤ T) (ρ : Plane → ℝ) (m n : ℕ) (X Y : Trajectory T) :
    Continuous (fun s => mixedGap ρ m n (unfoldPath ht X s) (unfoldPath ht Y s)) :=
  (((fourthAt_cont ρ n).comp (unfold_cont ht X)).sqrt.add
    ((fourthAt_cont ρ n).comp (unfold_cont ht Y)).sqrt).mul
      ((fourthGap_cont ρ m n).comp (unfold_cont ht (X-Y))).sqrt

theorem Spends.mixed_limit (hx : Spends ht ρ ν χ X B) (hy : Spends ht ρ ν χ Y B')
    (H : Cutoff ρ) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop) :
    Tendsto (fun j => ∫ s, 2*χ*mixedGap ρ (φ j) (ψ j)
      (unfoldPath ht X s) (unfoldPath ht Y s) ∂timeLaw T) atTop (𝓝 0) := by
  rcases hc.eq_or_lt with hχ|hχ
  · simp [← hχ]
  have hh := (hx.sub hy hn hc).fourthGap_zero H hn hχ hφ hψ
  have hp (Z : Trajectory T) {b : ℝ} (hz : Spends ht ρ ν χ Z b) :=
    sqrt_limit (fun i => (fourthAt_cont ρ (ψ i)).comp (unfold_cont ht Z))
      (fun i => (fourthGap_cont ρ (φ i) (ψ i)).comp (unfold_cont ht (X-Y)))
      (fun _ _ => sq_nonneg _) (fun _ _ => fourthGap_nn _ _ _ _)
      ((hψ.eventually (eventually_gt_atTop 0)).mono fun _ hj => hz.fourth_bound hn hχ hj) hh
  have hu := ((hp X hx).add (hp Y hy)).const_mul (2*χ)
  rw [add_zero,mul_zero] at hu
  refine hu.congr fun j => ?_
  have hi (Z : Trajectory T) := time_int ((((fourthAt_cont ρ (ψ j)).comp
    (unfold_cont ht Z)).sqrt.mul ((fourthGap_cont ρ (φ j) (ψ j)).comp
      (unfold_cont ht (X-Y))).sqrt)) T
  simp only [Function.comp_apply]
  erw [← integral_add (hi X) (hi Y),integral_const_mul]
  simp only [mixedGap,Pi.mul_apply,Function.comp_apply,add_mul,unfold_sub]

end Kawasaki.Energy

