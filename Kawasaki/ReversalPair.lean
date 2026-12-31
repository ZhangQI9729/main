import Kawasaki.FieldFisher
import Kawasaki.ModePolynomial
import Kawasaki.DistributionField
import Kawasaki.RealForcing

/-! Smooth directional integration by parts. Convert sharp disks to sums of orthonormal real modes. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {u v : Spectrum} {k : Frequency} {J : ℕ} {i : RealMode}

namespace RealMode

theorem disk_cofinal : Tendsto disk atTop atTop := by
  rw [tendsto_atTop]
  intro S
  change ∀ᶠ J : ℕ in atTop, ∀ i ∈ S, i ∈ disk J
  apply (eventually_all_finset S).mpr
  intro i _
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (freqLen i))).mono
    fun _ h => mem_disk.mpr h

private theorem pair_flip (hu : RealSpectrum u) (hv : RealSpectrum v) (i : RealMode) :
    read u i * read v i + read u (flip i) * read v (flip i) =
    (u (-address i) * v (address i)).re +
      (u (-address (flip i)) * v (address (flip i))).re := by
  rcases i with ⟨i,b⟩
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  cases b <;> simp [address,flip,read,phase,hu _,hv _,Complex.mul_re,Complex.mul_im] <;>
    ring_nf <;> rw [hs] <;> ring

theorem disk_pair (hu : RealSpectrum u) (hv : RealSpectrum v) (h0 : v 0 = 0) (J : ℕ) :
    ∑ i ∈ cut J, read u i * read v i = ∑ k ∈ disk J, (u (-k) * v k).re := by
  let F i := read u i * read v i
  let G k := (u (-k) * v k).re
  have he : ∑ i ∈ cut J, (F i + F (flip i)) =
      ∑ i ∈ cut J, (G (address i) + G (address (flip i))) :=
    Finset.sum_congr rfl fun i _ => pair_flip hu hv i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,flip_sum J F,
    flip_sum J (fun i => G (address i)),sum_cut J G (by simp [G,h0])] at he
  change ∑ i ∈ cut J, F i = ∑ k ∈ disk J, G k
  linarith only [he]

end RealMode

theorem real_of_real_test {f : C(Torus,ℂ)} (hf : ∀ x, conj (f x) = f x) :
    RealSpectrum (fourierT f) := by
  intro k
  simp only [fourierT,← integral_conj,charT_neg,map_mul,hf,starRingEnd_self_apply]

end Kawasaki

