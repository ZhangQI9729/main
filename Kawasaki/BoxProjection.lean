import Kawasaki.BoxCovariance

/-! Exact finite projection, including the deterministic zero mode. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

def project (N : ℕ) (ψ : Frequency → ℝ) (z : Spectrum) :=
  trigSum (freqBox N) (fun k => (ψ k:ℂ)*z k)

theorem project_zero (hψ : EvenSymbol ψ) (N : ℕ) (x : RealMode → ℝ) (v : Torus) :
    project N ψ (assemble 0 x) v =
      (↑(∑ i : box N, ψ i.val.1.val * (x i.val * i.val.value v)) : ℂ) := by
  have h := weighted_pair N hψ (fun i => x i * i.value v)
    (fun k => assemble 0 x k * charT k v) (by simp [assemble_zero])
    (fun i => (wave_pair x v i).symm)
  rw [h,project,trigSum_eval]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem project_shift (h : ψ 0 = 1) (N : ℕ) (x : RealMode → ℝ) (M : ℝ) (v : Torus) :
    project N ψ (assemble M x) v = (M:ℂ) + project N ψ (assemble 0 x) v := by
  have hz : (0:Frequency) ∈ freqBox N := mem_freqBox.mpr ⟨Nat.zero_le _,Nat.zero_le _⟩
  rw [← sub_eq_iff_eq_add,project,project,trigSum_eval,trigSum_eval,
    ← sum_sub_distrib,sum_eq_single_of_mem 0 hz]
  · simp [h,assemble_zero]
  · exact fun k _ hk => by rw [assemble_ne hk,sub_self]

theorem project_grid (hψ : EvenSymbol ψ) (h : ψ 0 = 1) (N : ℕ) (x : RealMode → ℝ)
    (M : ℝ) (v : Grid N) :
    project N ψ (assemble M x) (gridPoint v) =
      (↑(M + lin (basis N ψ v) ((box N).restrict x)) : ℂ) := by
  rw [project_shift h,project_zero hψ,Complex.ofReal_add]
  congr 2
  exact sum_congr rfl fun i _ => by simp only [basis,Finset.restrict]; ring

theorem project_cont (N : ℕ) (ψ : Frequency → ℝ) : Continuous (project N ψ) :=
  (trigSum_cont _).comp (continuous_pi fun _ => continuous_const.mul (continuous_apply _))

theorem project_support (N : ℕ) (ψ : Frequency → ℝ) (z : Spectrum) :
    covers (freqBox N) (fourierT (project N ψ z)) := by
  intro k hk
  rw [project,fourierT_sum,if_neg hk]

theorem project_mono (h : l ≤ N) (hψ : ∀ k, k ∉ freqBox l → ψ k = 0) (z : Spectrum) :
    project N ψ z = project l ψ z := by
  symm
  apply sum_subset (freqBox_mono h)
  exact fun k _ hk => by ext v; simp [hψ _ hk]

end Chaos
end Kawasaki
