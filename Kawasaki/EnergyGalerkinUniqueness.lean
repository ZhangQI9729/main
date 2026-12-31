import Kawasaki.EnergyDiskEnergy

/-! Uniqueness for any prescribed continuous input, including inputs outside the support of the stationary law. -/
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
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

theorem Galerkin.fixed (hy : Galerkin ht ρ D M ν A χ n p w Y) : diskPath n Y = Y :=
  ContinuousMap.ext fun t => (hy.band t).disk_eq

theorem Galerkin.comparison_mode (hx : Galerkin ht ρ D M ν A χ n p w X)
    (hy : Galerkin ht ρ D M ν A χ n p w Y) (H : Cutoff ρ) (hn : 0 < n)
    (hi : i ∈ cut n) :
    Changes T (fun t => amplitudes (unfoldPath ht (X-diskPath n Y) t) i)
      (fun t => diskSpeed D M ν A χ n (unfoldPath ht X t) (unfoldPath ht Y t)
        (diskBlock H D M 3 n (unfoldPath ht Y t)) i) := by
  have hf (V : Trajectory T) := (time_int ((linearPart_cont ν A i).comp (unfold_cont ht V))
    T).sub ((time_int ((sharpCube_cont H hn D M i).comp (unfold_cont ht V)) T).const_mul
      (χ*rate i))
  simp only [Function.comp_def,Pi.sub_def] at hf
  simp_rw [hy.fixed,diskSpeed_eq _ _ _ _ _ hi,block_cube_mode]
  refine ⟨(hf X).sub (hf Y),fun t hs => ?_⟩
  have hu := (hx.integral H hn hi ⟨t,hs⟩).trans (hy.integral H hn hi ⟨t,hs⟩).symm
  rw [integral_sub ((hf X).mono_measure (time_le hs.2)) ((hf Y).mono_measure (time_le hs.2)),
    unfold_sub,unfold_sub,sub_amp,sub_amp,
    unfold_at ht X hs,unfold_at ht X (left_mem_Icc.mpr ht),
    unfold_at ht Y hs,unfold_at ht Y (left_mem_Icc.mpr ht)]
  linarith only [hu]

theorem Galerkin.unique (hx : Galerkin ht ρ D M ν A χ n p w X)
    (hy : Galerkin ht ρ D M ν A χ n p w Y) (H : Cutoff ρ)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) : X = Y := by
  obtain ⟨C,hd⟩ := dual_exists H
  let Q := fun t => diskBlock H D M 3 n (unfoldPath ht Y t)
  have hq : MemLp Q 8 (timeLaw T) :=
    time_cont_lp ((diskBlock_cont H D M 3 n).comp (unfold_cont ht Y)).continuousOn T
  have he : diskDefect ht D M n Y Q = 0 := by
    simp only [diskDefect,diskError,accum,Q,block_keep H hn D M (le_refl 3),sub_self,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
  refine ContinuousMap.ext fun s => sub_eq_zero.mp (norm_eq_zero.mp ?_)
  have h := hx.disk_stability (Y := Y) (by rw [hy.fixed,hx.start,hy.start]) hq
    (ae_of_all _ fun _ => block_poly_real H hn D M 3 _)
    (fun _ hi => hx.comparison_mode hy H hn hi) hd hn hν hc s
  rw [he,mul_zero,mul_zero,hy.fixed,ContinuousMap.sub_apply] at h
  nlinarith

end Kawasaki.Energy

