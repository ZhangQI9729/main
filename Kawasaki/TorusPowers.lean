import Kawasaki.TorusSeries

/-! Frequencies of products and powers of trigonometric polynomials. -/
open MeasureTheory Finset Real
noncomputable section
namespace Kawasaki
variable {N M : ℕ} {k l : Frequency} {f g : C(Torus,ℂ)} {ρ : Plane → ℝ}

theorem freqBox_add (hk : k ∈ freqBox N) (hl : l ∈ freqBox M) : k+l ∈ freqBox (N+M) := by
  simp only [mem_freqBox,InBox, Prod.fst_add, Prod.snd_add] at *
  exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add hk.1 hl.1),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add hk.2 hl.2)⟩

theorem fourierT_mul_finite {S : Finset Frequency} (hf : covers S (fourierT f)) (g : C(Torus,ℂ))
    (k : Frequency) :
    fourierT (f*g) k = ∑ l ∈ S, fourierT f l * fourierT g (k-l) := by
  conv_lhs => rw [← finite_inversion hf]
  exact fourierT_mul_trig _ _ _ _

theorem covers.mul (hf : covers (freqBox N) (fourierT f))
    (hg : covers (freqBox M) (fourierT g)) :
    covers (freqBox (N+M)) (fourierT (f*g)) := by
  intro k hk
  rw [fourierT_mul_finite hf g]
  refine sum_eq_zero fun l hl => ?_
  have hh : k-l ∉ freqBox M := fun ht => hk (by simpa using freqBox_add hl ht)
  rw [hg _ hh, mul_zero]

theorem covers.pow (hf : covers (freqBox N) (fourierT f)) (m : ℕ) :
    covers (freqBox (m*N)) (fourierT (f^m)) := by
  induction m with
  | zero =>
    have he : (1:C(Torus,ℂ)) = trigSum (freqBox 0) (fun _ => 1) := by
      ext v; simp
    rw [pow_zero,zero_mul,he]
    exact fun k hk => by rw [fourierT_sum,if_neg hk]
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul hf

theorem grid_exact_reconstruct (hMN : M ≤ N) (hf : covers (freqBox M) (fourierT f)) :
    extension (fun x : Grid N => f (gridPoint x)) = f := by
  apply fourierT_injective
  have ht : covers (freqBox N) (fourierT f) :=
    fun k hk => hf k (fun hm => hk (freqBox_mono hMN hm))
  conv_lhs => rw [← finite_inversion ht]
  exact extension_grid_trig ht

theorem Cutoff.grid_exact (h : Cutoff ρ) {J : ℝ} (hJ : 0 < J) (hM : 2*(M:ℝ) ≤ J)
    (hN : M ≤ N) (hf : covers (freqBox M) (fourierT f)) :
    extension (gridOp (cutSymbol ρ J) (fun x : Grid N => f (gridPoint x))) = f := by
  apply fourierT_injective
  funext k
  rw [gridOp_ext_coeff, grid_exact_reconstruct hN hf]
  by_cases hk : k ∈ freqBox M
  · rw [h.one hJ ((freqLen_box (mem_freqBox.mp hk)).trans hM),Complex.ofReal_one,one_mul]
  rw [hf k hk,mul_zero]

end Kawasaki
