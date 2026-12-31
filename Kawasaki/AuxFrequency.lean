import Kawasaki.Counterterm
import Kawasaki.BandWeights

/-! §3. Auxiliary time scale and pointwise limits of the nonzero
Fourier modes in both temperature regimes. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace Kawasaki

variable {a d b g ν A : ℝ} {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {N : ℕ} {k : Frequency}

theorem unit_frequency (h : k ≠ 0) : 1 ≤ freqLen k := by
  by_contra! hn
  have h1 := (coord_le_freqLen k 0).trans_lt hn
  have h2 := (coord_le_freqLen k 1).trans_lt hn
  simp [coord] at h1 h2
  norm_cast at h1 h2
  have a := abs_lt.mp h1
  have b := abs_lt.mp h2
  apply h
  exact Prod.ext (show k.1 = 0 by omega) (show k.2 = 0 by omega)

theorem lowest_omega (h : k ≠ 0) : 4*π^2 ≤ omega k := by
  rw [omega_len]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (unit_frequency h))

theorem fluct_pos (hd : 0 < d) (b : ℝ) (N : ℕ) : 0 < fluctScale d b (mesh N) := by
  have := mesh_pos N
  unfold fluctScale amplitude
  positivity

theorem fluct_limit (hn : Tendsto size atTop atTop) (hd : 0 < d) (hb : b < 1) :
    Tendsto (fun n => fluctScale d b (mesh (size n))) atTop atTop := by
  have hp : 0 < 2-2*b := by linarith
  have h : Tendsto (fun n => mesh (size n) ^ (2-2*b) / d^2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa only [zero_div] using ((mesh_pow hp).comp hn).div_const (d^2)
    · have := mesh_pos (size n)
      exact Set.mem_Ioi.mpr (by positivity)
  apply h.inv_tendsto_nhdsGT_zero.congr'
  filter_upwards with n
  rw [fluct_power (mesh_pos _),show 2*b-2 = -(2-2*b) by ring,
    Real.rpow_neg (mesh_pos _).le,Pi.inv_apply,inv_div,div_eq_mul_inv]

theorem fluct_identity {ε : ℝ} (he : 0 < ε) (ha : 0 < a) (d b : ℝ) :
    fluctScale d b ε = 2*a*d^2*(ε^2/(2*accel a b ε)) := by
  have heq := fluct_range he 1 d b
  have h := range_balance he a 1 b
  have hp : 0 < physRange 1 b ε := by unfold physRange rangeParam; positivity
  apply mul_right_cancel₀ (pow_ne_zero 2 hp.ne')
  rw [heq,mul_assoc _ (ε^2/_),h]
  field_simp

def Kac.auxDecay (S : Kac (Grid N)) (Q θ : ℝ) (i : Frequency) :=
  Q*(1-θ*S.symbol (index N i))

def Kac.auxVariance (S : Kac (Grid N)) (Q θ : ℝ) (i : Frequency) :=
  if i = 0 then 0 else S.symbol (index N i)^2/S.auxDecay Q θ i

theorem temp_shift (ha : 0 < a)
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) :
    Tendsto (fun n => fluctScale d b (mesh (size n)) * (β n-1)) atTop (𝓝 (2*a*d^2*A)) := by
  apply (ht.const_mul (2*a*d^2)).congr'
  filter_upwards with n
  rw [fluct_identity (mesh_pos _) ha,tempScale]
  ring

theorem aux_decay_limit (hn : Tendsto size atTop atTop) (ha : 0 < a) (hb : b < 1)
    (hl : ∀ s, LowFrequency size K a b ν s)
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) (i : Frequency) :
    Tendsto (fun n => (K n).auxDecay (fluctScale d b (mesh (size n))) (β n) i)
      atTop (𝓝 (2*a*d^2*(ν*omega i-A))) := by
  have he := hl {i} i (mem_singleton_self _)
  have hv := symbol_tendsto (mesh_tendsto.comp hn) (fun _ => mesh_pos _) ha hb he
  have h := (he.const_mul (2*a*d^2)).sub ((temp_shift (d := d) ha ht).mul hv)
  rw [mul_one,← mul_sub] at h
  apply h.congr'
  filter_upwards with n
  rw [Kac.auxDecay,fluct_identity (mesh_pos _) ha,spectralGap]
  ring

theorem aux_stable (ha : 0 < a) (hd : 0 < d) (hν : 0 ≤ ν) (hA : A < 4*π^2*ν)
    (hi : k ≠ 0) : 0 < 2*a*d^2*(ν*omega k-A) := by
  have h := mul_le_mul_of_nonneg_left (lowest_omega hi) hν
  have hv : 0 < ν*omega k-A := by linarith
  positivity

theorem aux_variance_limit (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d)
    (hb : b < 1) (hl : ∀ s, LowFrequency size K a b ν s)
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) (hν : 0 ≤ ν) (hA : A < 4*π^2*ν) (hi : k ≠ 0) :
    Tendsto (fun n => (K n).auxVariance (fluctScale d b (mesh (size n))) (β n) k)
      atTop (𝓝 (1/(2*a*d^2*(ν*omega k-A)))) := by
  have he := hl {k} k (mem_singleton_self _)
  have hv := symbol_tendsto (mesh_tendsto.comp hn) (fun _ => mesh_pos _) ha hb he
  simpa only [one_pow,Kac.auxVariance,if_neg hi] using
    (hv.pow 2).div (aux_decay_limit hn ha hb hl ht k) (aux_stable ha hd hν hA hi).ne'

theorem Kac.variance_sum_one (S : Kac (Grid N)) (d b : ℝ) :
    ∑ i ∈ freqBox N, S.auxVariance (fluctScale d b (mesh N)) 1 i = S.counterterm d b := by
  have hi : (0:Frequency) ∈ freqBox N := by simp [InBox]
  rw [← add_sum_erase _ _ hi,show S.auxVariance (fluctScale d b (mesh N)) 1 0 = 0 by
    simp [auxVariance],zero_add]
  rw [counterterm,sum_div]
  apply sum_congr rfl; intro i hi
  rw [auxVariance,if_neg (mem_erase.mp hi).1,auxDecay,one_mul,mul_comm (fluctScale _ _ _),
    div_mul_eq_div_div]

end Kawasaki
