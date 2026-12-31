import Kawasaki.TorusDifferences

/-! Rapid decay by taking a half-period finite difference in a largest
coordinate. The construction includes a separate estimate of the zero mode. -/
open Real Finset UnitAddTorus
noncomputable section
namespace Kawasaki

theorem charT_unit_step (k : Frequency) (t : ℝ) (i : Fin 2) :
    charT k (wrapT (t • unitVector i)) =
      fourier 1 (((coord k i:ℝ)*t : ℝ) : UnitAddCircle) := by
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]
  fin_cases i <;>
    simp [charT,mFourier,Fin.prod_univ_two,unitVector,coord,wrapT,fourier_apply]

theorem large_component {k : Frequency} (hk : k ≠ 0) :
    ∃ i, 1 ≤ |(coord k i:ℝ)| ∧ 1+freqLen k ≤ 3*|(coord k i:ℝ)| := by
  let M := max k.1.natAbs k.2.natAbs
  have he : 1 ≤ M := by
    by_contra! h
    apply hk
    unfold M at h
    apply Prod.ext <;> simp <;> omega
  have ht := freqLen_box (N := M) (k := k) ⟨le_max_left _ _,le_max_right _ _⟩
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast he
  have hh : 1+freqLen k ≤ 3*M := by linarith
  have hm : ∃ i, |(coord k i:ℝ)| = M := by
    rcases le_total k.1.natAbs k.2.natAbs with ha|ha
    · exact ⟨1,by rw [int_abs_cast]; simp [M,coord,max_eq_right ha]⟩
    · exact ⟨0,by rw [int_abs_cast]; simp [M,coord,max_eq_left ha]⟩
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,by rwa [hi],by rwa [hi]⟩

theorem phase_step {k : Frequency} (hk : k ≠ 0) :
    ∃ (i : Fin 2) (t : ℝ), 0 < t ∧ t ≤ 1 ∧ (1+freqLen k)*t ≤ 2 ∧
      1 ≤ ‖charT k (wrapT (t • unitVector i)) - 1‖ := by
  obtain ⟨i,hi,hl⟩ := large_component hk
  let t := (2*|(coord k i:ℝ)|)⁻¹
  have hc : 0 < |(coord k i:ℝ)| := by linarith
  have hp : 0 < t := by unfold t; positivity
  have ht : |(coord k i:ℝ)| * t = 1/2 := by unfold t; field_simp
  refine ⟨i,t,hp,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hi hp.le]
  · linarith [mul_le_mul_of_nonneg_right hl hp.le]
  rw [charT_unit_step]
  apply le_trans _ (circle_phase_lower _)
  have he : |(coord k i:ℝ)*t| = 1/2 := by rw [abs_mul,abs_of_pos hp,ht]
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [he,abs_one]),he]
  norm_num

def Rapid (u : Spectrum) :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k, (1+freqLen k)^m * ‖u k‖ ≤ C

theorem SmoothT.rapid {f : C(Torus,ℂ)} (hf : SmoothT f) : Rapid (fourierT f) := by
  intro m
  obtain ⟨C,hC,hb⟩ := hf.differences m
  refine ⟨‖f‖+C*2^m,by positivity,fun k => ?_⟩
  by_cases hk : k = 0
  · rw [hk,freqLen_zero,add_zero,one_pow,one_mul]
    exact (fourierT_le f _).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨i,t,ht,hl,hs,hp⟩ := phase_step hk
  have he := (fourierT_le _ k).trans (hb i t ht hl)
  rw [fourierT_difference,norm_mul,norm_pow] at he
  have hw := (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := m) hp)).trans he
  have hn := freqLen_nonneg k
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (1+freqLen k)^m)).trans
  rw [mul_left_comm,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs m) hC.le).trans
    (le_add_of_nonneg_left (norm_nonneg _))

end Kawasaki
