import Kawasaki.RealSpectrum
import Kawasaki.Hermite

/-! §2, e:cutoffext for every Hermite degree m. The frequency bound
is tracked through the recurrence before reconstructing from the grid. -/
open Finset
noncomputable section
namespace Kawasaki

def hermiteT : ℕ → C(Torus,ℂ) → ℝ → C(Torus,ℂ)
  | 0, _, _ => 1
  | 1, f, _ => f
  | n+2, f, c => f * hermiteT (n+1) f c - (((n:ℂ)+1)*c) • hermiteT n f c

theorem hermiteT_real {f : C(Torus,ℂ)} {v : Torus} {x : ℝ} (hx : (x:ℂ) = f v)
    (m : ℕ) (c : ℝ) : (H m x c : ℂ) = hermiteT m f c v := by
  induction m using Nat.twoStepInduction with
  | zero => simp [hermiteT]
  | one => exact hx
  | more n hn hn' =>
    rw [H,hermiteT,ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      smul_eq_mul]
    push_cast
    rw [hn,hn',hx]

theorem hermiteT_cont (m : ℕ) (c : ℝ) : Continuous (fun f => hermiteT m f c) := by
  induction m using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n hn hn' => exact (continuous_id.mul hn').sub (hn.const_smul _)

theorem covers.hermite {N : ℕ} {f : C(Torus,ℂ)}
    (hf : covers (freqBox N) (fourierT f)) (m : ℕ) (c : ℝ) :
    covers (freqBox (m*N)) (fourierT (hermiteT m f c)) := by
  induction m using Nat.twoStepInduction with
  | zero => simpa only [hermiteT,pow_zero] using hf.pow 0
  | one => simpa only [hermiteT,one_mul] using hf
  | more n hn hn' =>
    intro k hk
    rw [hermiteT,fourierT_sub,fourierT_smul,
      (hf.mul hn') k (by rw [show N+(n+1)*N=(n+2)*N by ring]; exact hk),
      hn k (fun h => hk (freqBox_mono (Nat.mul_le_mul_right N (by omega)) h)),mul_zero,sub_zero]

variable {N J : ℕ} {ρ : Plane → ℝ}

def cutoffWick (ρ : Plane → ℝ) (m J : ℕ) (c : ℝ) (u : Spectrum) :=
  hermiteT m (lowPass ρ J u) c

def gridCutWick (ρ : Plane → ℝ) (m J : ℕ) (c : ℝ) (f : Grid N → ℝ) (x : Grid N) :=
  H m (gridCut ρ J f x) c

theorem cutoffWick_support (ρ : Plane → ℝ) (m J : ℕ) (c : ℝ) (u : Spectrum) :
    covers (freqBox (2*m*J)) (fourierT (cutoffWick ρ m J c u)) := by
  have he : ⌈2*(J:ℝ)⌉₊ = 2*J := by rw [← Nat.cast_ofNat (R := ℝ) (n := 2),
    ← Nat.cast_mul,Nat.ceil_natCast]
  rw [show 2*m*J = m*(2*J) by ring]
  apply covers.hermite
  rw [lowPass,he]
  intro k hk
  rw [fourierT_sum,if_neg hk]

theorem Cutoff.cutoff_ext (h : Cutoff ρ) (hJ : 0 < J) (m : ℕ) (hN : 2*m*J ≤ N)
    (c : ℝ) (f : Grid N → ℝ) :
    extension (fun x => (gridCutWick ρ m J c f x : ℂ)) =
      cutoffWick ρ m J c (fourierT (extension (fun x => (f x : ℂ)))) := by
  let u := fourierT (extension (fun x => (f x : ℂ)))
  have he : (fun x => (gridCutWick ρ m J c f x : ℂ)) =
      (fun x : Grid N => cutoffWick ρ m J c u (gridPoint x)) :=
    funext fun x => hermiteT_real (h.gridCut_eq (Nat.cast_pos.mpr hJ) f x) m c
  rw [he]
  exact grid_exact_reconstruct hN (cutoffWick_support _ _ _ _ _)

end Kawasaki
