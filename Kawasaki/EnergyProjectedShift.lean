import Kawasaki.EnergyGalerkin

/-! Exact equivalence after subtraction of the projected stochastic convolution. -/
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

theorem galSpeed_int (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ : ℝ)
    (X Q : Trajectory T) (i : RealMode) (s : Window T) :
    (∫ t, galSpeed ht ρ D M ν A χ n X Q i t ∂timeLaw s) =
      (∫ t, linearPart ν A i (unfoldPath ht X t) ∂timeLaw s) + forcing ht A i s Q -
      χ*rate i*(∫ t, sharpCube ρ D M n i (unfoldPath ht (X+Q) t) ∂timeLaw s) := by
  have ha := time_int ((linearPart_cont ν A i).comp (unfold_cont ht X)) s
  have hb := (time_int (((continuous_apply i).comp amplitudes_cont).comp
    (unfold_cont ht Q)) s).const_mul (A*rate i)
  have hc := (time_int ((sharpCube_cont H hn D M i).comp (unfold_cont ht (X+Q))) s).const_mul
    (χ*rate i)
  have hf := ha.add hb
  simp only [Pi.add_def,Function.comp_def] at ha hb hc hf
  rw [forcing]
  unfold galSpeed
  rw [integral_sub hf hc,integral_add ha hb,integral_const_mul,integral_const_mul]

theorem galSpeed_cont (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ : ℝ)
    (X Q : Trajectory T) (i : RealMode) :
    Continuous (galSpeed ht ρ D M ν A χ n X Q i) :=
  (((linearPart_cont ν A i).comp (unfold_cont ht X)).add (continuous_const.mul
    (((continuous_apply i).comp amplitudes_cont).comp (unfold_cont ht Q)))).sub
    (continuous_const.mul ((sharpCube_cont H hn D M i).comp (unfold_cont ht (X+Q))))

theorem LinearReference.galerkin_mode (hz : LinearReference ht H M ν w Z) (hn : 0 < n)
    (hi : i ∈ cut n) (D A χ : ℝ) (X : Trajectory T) (s : Window T) :
    weakNoise ht ν A 0 i s (X+diskPath n Z) 0 +
      χ*rate i*(∫ t, sharpCube ρ D M n i (unfoldPath ht (X+diskPath n Z) t) ∂timeLaw s) =
        w i s ↔
    amplitudes (X s) i = amplitudes (X ⟨0,le_rfl,ht⟩) i +
      ∫ t, galSpeed ht ρ D M ν A χ n X (diskPath n Z) i t ∂timeLaw s := by
  rw [weakNoise_split,hz.disk_weak hi,weakNoise,galSpeed_int ht H hn]
  constructor <;> intro h <;> linarith

theorem LinearReference.galerkin_iff (hz : LinearReference ht H M ν w Z)
    (hn : 0 < n) (D A χ : ℝ) (p : Phase) (X : Trajectory T) :
    Galerkin ht ρ D M ν A χ n p w (X+diskPath n Z) ↔ ProjectedShift ht ρ D M ν A χ n p Z X := by
  constructor
  · intro hx
    have hb (s) : InBand n (X s) := by
      have hh := (hx.band s).sub (diskPhase_band n (Z s))
      change InBand n (X s + diskPhase n (Z s) - diskPhase n (Z s)) at hh
      rwa [add_sub_cancel_right] at hh
    refine ⟨hb,eq_sub_iff_add_eq.mpr hx.start,fun i hi =>
      ⟨time_int (galSpeed_cont _ H hn _ _ _ _ _ _ _ _) T,fun t hs => ?_⟩⟩
    rw [unfold_at ht X hs,unfold_at ht X (left_mem_Icc.mpr ht)]
    exact (hz.galerkin_mode hn hi D A χ X ⟨t,hs⟩).mp (hx.equation i hi _)
  intro hx
  refine ⟨fun s => (hx.band s).add (diskPhase_band _ _),eq_sub_iff_add_eq.mp hx.start,
    fun i hi s => (hz.galerkin_mode hn hi D A χ X s).mpr ?_⟩
  have h := (hx.equation i hi).eq s s.property
  rwa [unfold_eq,unfold_at ht X (left_mem_Icc.mpr ht)] at h

end Kawasaki.Energy

