import Kawasaki.NoisePowers

/-! Exact cutoff coupling on all modes of the grid. -/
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

theorem project_restrict (hψ : EvenSymbol ψ) (h0 : ψ 0 = 1)
    (x : RealMode → ℝ) (i : Grid N) :
    (gaussianGrid N ψ ((box N).restrict x) i:ℂ) =
      Chaos.project N ψ (RealMode.assemble 0 x) (gridPoint i) := by
  simpa only [gaussianGrid,zero_add,Complex.ofReal_zero] using (project_grid hψ h0 N x 0 i).symm

theorem grid_filter (ψ : Frequency → ℝ) (x : Spectrum) (i : Grid N) :
    gridOp ψ (fun j => Chaos.project N 1 x (gridPoint j)) i =
      Chaos.project N ψ x (gridPoint i) := by
  simp only [gridOp,Chaos.project,grid_restrict_dft,Pi.one_apply,Complex.ofReal_one,
    _root_.one_mul]
  rw [sum_index,trigSum_eval]
  exact sum_congr rfl fun k hk => by rw [centered_index (mem_freqBox.mp hk),charT_grid]

theorem cut_gaussian (H : Cutoff ρ) (hJ : 0 < J) (z : box N → ℝ) :
    gridCut ρ J (gaussianGrid N 1 z) = gaussianGrid N (cutSymbol ρ J) z := by
  classical
  let x (i : RealMode) : ℝ := if h : i ∈ box N then z ⟨i,h⟩ else 0
  have he : (box N).restrict x = z := by funext i; simp [Finset.restrict,x]
  rw [← he]
  funext i
  have hp := cut_pass H hJ
  simp only [gridCut,project_restrict (ψ := 1) (fun _ => rfl) rfl x,grid_filter]
  rw [← project_restrict hp.even hp.zero,Complex.ofReal_re]

def sample (K : Kac (Grid N)) (Q : ℝ) (q : ℕ) (ψ : Frequency → ℝ) :=
  sampledPower (weights N (K.auxVariance Q 1)) (Chaos.basis N ψ) 0 q

theorem Critical.sample_one (a : Critical K β Q δ m c B D r C) (q : ℕ)
    (z : box N → ℝ) :
    wick C q (gaussianGrid N 1 z) = sample K Q q 1 z := by
  funext i
  have he := basis_variance (ψ := 1) (fun _ => rfl) a.cov.even a.cov.zero N i
  simp only [Pi.one_apply,one_pow,_root_.one_mul,a.renorm] at he
  rw [sample,sampledPower,he,zero_add]; rfl

theorem sample_cut (K : Kac (Grid N)) (Q : ℝ) (q : ℕ) (H : Cutoff ρ)
    (hJ : 0 < J) (z : box N → ℝ) :
    gridCutWick ρ q J (cutVar K Q ρ J) (gaussianGrid N 1 z) =
      sample K Q q (cutSymbol ρ J) z := by
  funext i
  have he := basis_variance (cut_pass H hJ).even (variance_even K Q 1)
    (by simp [Kac.auxVariance]) N i
  rw [sample,sampledPower,he,zero_add,gridCutWick,cut_gaussian H hJ]; rfl

theorem sample_full (K : Kac (Grid N)) (Q : ℝ) (q : ℕ) (H : Cutoff ρ)
    (hJ : 0 < J) (hN : 2*N ≤ J) :
    sample K Q q (cutSymbol ρ J) = sample K Q q 1 := by
  have he : Chaos.basis N (cutSymbol ρ J) = Chaos.basis N 1 := by
    funext x i
    have hi := mem_freqBox.mp (mem_box.mp i.property)
    have hj : freqLen i.val.1.val ≤ J := (freqLen_box hi).trans (by exact_mod_cast hN)
    rw [Chaos.basis,Chaos.basis,(cut_pass H hJ).one _ hj]; rfl
  rw [sample,sample,he]

end Kawasaki.Auxiliary
