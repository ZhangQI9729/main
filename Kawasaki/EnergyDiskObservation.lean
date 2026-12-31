import Kawasaki.EnergyDiskResidual

/-! The reference field and the Galerkin equation have the same increments in the retained modes. -/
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

structure Tracks (ht : 0 ≤ T) (M D ν A χ : ℝ) (φ : ℕ → ℕ) (p : Phase) (w : Noise T)
    (Y : Trajectory T) (P Q : ℝ → Rough H) : Prop where
  ready : Ready M D χ T φ P Q
  values : ∀ t, unfoldPath ht Y t = loc (P t)
  init : Y ⟨0,le_rfl,ht⟩ = p
  equation : ∀ i (s : Window T), obs ν A χ i P Q s = w i s

theorem Tracks.mode (h : Tracks ht M D ν A χ φ p w Y P Q) (i : RealMode) (t : ℝ) :
    Comparison.mode i (P t) = amplitudes (unfoldPath ht Y t) i := by
  rw [h.values,loc_mode]; rfl

theorem Tracks.diskSpeed (h : Tracks ht M D ν A χ φ p w Y P Q) (hi : i ∈ cut n)
    (X : Trajectory T) (t : ℝ) :
    Energy.diskSpeed D M ν A χ n (unfoldPath ht X t) (unfoldPath ht Y t) (Q t) i =
      (linearPart ν A i (unfoldPath ht X t) - χ*rate i*
        sharpCube ρ D M n i (unfoldPath ht X t)) - velocity ν A χ i (P t) (Q t) := by
  rw [diskSpeed_eq _ _ _ _ _ hi,velocity_mode,h.mode]
  rfl

theorem Galerkin.integral (hx : Galerkin ht ρ D M ν A χ n p w X) (H : Cutoff ρ)
    (hn : 0 < n) (hi : i ∈ cut n) (s : Window T) :
    amplitudes (X s) i - amplitudes (X ⟨0,le_rfl,ht⟩) i -
      (∫ t, linearPart ν A i (unfoldPath ht X t) - χ*rate i*
        sharpCube ρ D M n i (unfoldPath ht X t) ∂timeLaw s) = w i s := by
  have ha := time_int ((linearPart_cont ν A i).comp (unfold_cont ht X)) s
  have hb := (time_int ((sharpCube_cont H hn D M i).comp (unfold_cont ht X)) s).const_mul
    (χ*rate i)
  simp only [Function.comp_def] at ha hb
  have he := hx.equation i hi s
  rw [integral_sub ha hb,integral_const_mul]
  simp only [weakNoise,zero_mul,add_zero] at he
  linarith only [he]

theorem Galerkin.disk_change (hx : Galerkin ht ρ D M ν A χ n p w X)
    (h : Tracks ht M D ν A χ φ p w Y P Q) (hn : 0 < n) (hi : i ∈ cut n) :
    Changes T (fun t => amplitudes (unfoldPath ht (X-diskPath n Y) t) i)
      (fun t => diskSpeed D M ν A χ n (unfoldPath ht X t) (unfoldPath ht Y t) (Q t) i) := by
  have ha := time_int ((linearPart_cont ν A i).comp (unfold_cont ht X)) T
  have hb := (time_int ((sharpCube_cont H hn D M i).comp (unfold_cont ht X)) T).const_mul
    (χ*rate i)
  have hc := h.ready.velocity_int ν A i
  have hf := ha.sub hb
  simp only [Pi.sub_def,Function.comp_def] at hf
  simp_rw [h.diskSpeed hi X]
  refine ⟨hf.sub hc,fun t hs => ?_⟩
  have hu := (hx.integral H hn hi ⟨t,hs⟩).trans (h.equation i ⟨t,hs⟩).symm
  rw [obs,intervalIntegral.integral_of_le hs.1,h.mode,h.mode] at hu
  have hy (s) : amplitudes (unfoldPath ht (diskPath n Y) s) i =
      amplitudes (unfoldPath ht Y s) i := disk_amp hi _
  rw [integral_sub (hf.mono_measure (time_le hs.2)) (hc.mono_measure (time_le hs.2)),
    unfold_sub,unfold_sub,sub_amp,sub_amp,hy,hy,
    unfold_at ht X hs,unfold_at ht X (left_mem_Icc.mpr ht)]
  unfold timeLaw
  linarith only [hu]

end Kawasaki.Energy

