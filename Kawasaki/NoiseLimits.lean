import Kawasaki.NoiseTransfer
import Kawasaki.RadiusWeight

/-! Vanishing of the grid error and convergence of the counterterm
at each fixed smooth cutoff. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}
variable {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {J L n l : ℕ} {q : ℕ} {v₀ : Torus} {z₀ : ℂ}
open scoped ContDiff
variable {size : ℕ → ℕ} {a d b g : ℝ}

theorem scaled_log (hn : Tendsto size atTop atTop) (hb : 0 < b) (d : ℝ) (p : ℕ) :
    Tendsto (fun n => amplitude d b (mesh (size n)) * width (size n)^p) atTop (𝓝 0) := by
  by_cases hp : p = 0
  · simpa [hp] using amplitude_zero hn hb d
  have hp' : 0 < (p:ℝ) := by positivity
  have he := ((scaled_width hn (show 0 < b/p by positivity)).pow p).const_mul d
  rw [zero_pow hp,mul_zero] at he
  apply he.congr'
  filter_upwards with n
  rw [mul_pow,← rpow_mul_natCast (mesh_pos _).le,div_mul_cancel₀ _ hp'.ne',amplitude,mul_assoc]

theorem gridLoss_limit (hn : Tendsto size atTop atTop) (H : Cutoff ρ)
    (B c D r d : ℝ) (q p : ℕ) :
    Tendsto (fun n => gridLoss H B c D r (amplitude d (1/2) (mesh (size n))) (size n) q p)
      atTop (𝓝 0) := by
  let A := 32*H.smoothC*(2*(fieldPrice H B)^q)
  have he := (scaled_log hn (by norm_num : (0:ℝ)<1/2) d
    ((2+2*q)*(2*p)+(q*(2*p)+1))).const_mul (A^(2*p)*polyCost B c D r (q*(2*p)))
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with n
  unfold gridLoss blockPrice A
  rw [pow_add (width _),pow_mul (width _) (2+2*q),pow_add (width _),pow_mul (width _) 2 q]
  simp only [mul_pow]
  ring

theorem cutVar_eq {J : ℝ} (K : Kac (Grid N)) (Q : ℝ) (H : Cutoff ρ) (hJ : 0 < J)
    (hN : ⌈2*J⌉₊ ≤ N) :
    cutVar K Q ρ J = ∑ k ∈ freqBox (⌈2*J⌉₊), cutSymbol ρ J k^2*K.auxVariance Q 1 k := by
  symm
  apply sum_subset (freqBox_mono hN)
  intro k _ hk
  have he : cutSymbol ρ J k = 0 := by
    apply H.zero (by positivity)
    exact le_of_not_ge fun hl => hk (mem_freqBox.mpr (inBox_of_freqLen (hl.trans (Nat.le_ceil _))))
  rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]

theorem cutVar_real_limit {J : ℝ} {S : ∀ n, Kac (Grid (size n))} {F : Plane → ℝ}
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
    (hk : ∀ᶠ n in atTop, (S n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (H : Cutoff ρ) (hJ : 0 < J) :
    Tendsto (fun n => cutVar (S n) (fluctScale d (1/2) (mesh (size n))) ρ J)
      atTop (𝓝 (varianceAt ρ (wickScale a d (moment2 F / (4*a*g^2))) false J)) := by
  have hb : (0:ℝ) < 1/2 := by norm_num
  have hb' : (1:ℝ)/2 < 1 := by norm_num
  have hν := h.diffusion_positive hf hn ha hg hd hb hb' hk
  have hθ : Tendsto (fun n => tempScale (mesh (size n)) (accel a (1/2) (mesh (size n))) 1)
      atTop (𝓝 0) := by simp [tempScale]
  obtain ⟨_,he⟩ := h.rates hf hn ha hg hd hb hb' hk hθ (by positivity)
  let V := wickScale a d (moment2 F / (4*a*g^2))
  have hv (i : Frequency) : Tendsto (fun n =>
      (S n).auxVariance (fluctScale d (1/2) (mesh (size n))) 1 i) atTop (𝓝 (freeVariance V i)) := by
    by_cases hi : i = 0
    · simp [hi,Kac.auxVariance,freeVariance]
    have ht := (he i hi).2.2
    rw [freeVariance,if_neg hi]
    convert ht using 2
    unfold V wickScale
    rw [one_div,div_inv_eq_mul,one_div,sub_zero]
    ring_nf
  have hu := tendsto_finset_sum (freqBox (⌈2*J⌉₊))
    (fun i _ => (hv i).const_mul (cutSymbol ρ J i^2))
  apply hu.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop (⌈2*J⌉₊))] with n hn'
  exact (cutVar_eq _ _ H hJ hn').symm

theorem cutVar_limit {S : ∀ n, Kac (Grid (size n))} {F : Plane → ℝ}
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
    (hk : ∀ᶠ n in atTop, (S n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (H : Cutoff ρ) (hJ : 0 < J) :
    Tendsto (fun n => cutVar (S n) (fluctScale d (1/2) (mesh (size n))) ρ J)
      atTop (𝓝 (smoothVariance ρ (wickScale a d (moment2 F / (4*a*g^2))) J)) := by
  simpa only [Cutoff.variance_smooth] using
    cutVar_real_limit h hf hn ha hg hd hk H (show 0 < (J:ℝ) by positivity)

end Kawasaki.Auxiliary

