import Kawasaki.ModeCoordinates
import Kawasaki.AuxFrequency

/-! Sharp radial cutoff on the real Fourier coordinates. -/
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate NNReal ENNReal
noncomputable section
namespace Kawasaki
variable {D a d ν A M : ℝ} {k : Frequency} {i : RealMode}
namespace RealMode

def address (i : RealMode) : Frequency := if i.2 then -i.1.val else i.1.val

theorem address_ne (i : RealMode) : address i ≠ 0 := by
  unfold address
  split <;> simp [i.1.nonzero]

theorem address_inj : Function.Injective address := by
  rintro ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;> simp only [address,if_true,Bool.false_eq_true,if_false,neg_inj]
  · exact fun e => congrArg (fun k => (k,false)) (Subtype.ext e)
  · exact fun e => False.elim (i.no_pair j (by rw [e,neg_add_cancel]))
  · exact fun e => False.elim (i.no_pair j (by rw [← e,add_neg_cancel]))
  · exact fun e => congrArg (fun k => (k,true)) (Subtype.ext e)

theorem address_of_nonzero (hk : k ≠ 0) : k ∈ Set.range address := by
  rcases (frequency_cases k).resolve_left hk with h|h
  · exact ⟨(⟨k,h⟩,false),rfl⟩
  · exact ⟨(⟨-k,h⟩,true),neg_neg _⟩

theorem address_length (i : RealMode) : freqLen (address i) = freqLen i.1.val := by
  unfold address; split <;> simp

def disk (J : ℕ) := (freqBox J).filter (fun k => freqLen k ≤ J)

theorem mem_disk {J : ℕ} : k ∈ disk J ↔ freqLen k ≤ J := by
  rw [disk,Finset.mem_filter,and_iff_right_iff_imp]
  exact fun hk => mem_freqBox.mpr (inBox_of_freqLen hk)

def cut (J : ℕ) := (disk J).preimage address address_inj.injOn

theorem mem_cut {J : ℕ} : i ∈ cut J ↔ freqLen i.1.val ≤ J := by
  rw [cut,Finset.mem_preimage,mem_disk,address_length]

theorem cut_cofinal : Tendsto cut atTop atTop := by
  rw [tendsto_atTop]
  intro S
  change ∀ᶠ J : ℕ in atTop, ∀ i ∈ S, i ∈ cut J
  apply (eventually_all_finset S).mpr
  intro i _
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (freqLen i.1.val))).mono
    fun _ h => mem_cut.mpr h

theorem sum_cut {E : Type} [AddCommMonoid E] (J : ℕ) (g : Frequency → E) (h : g 0 = 0) :
    ∑ i ∈ cut J, g (address i) = ∑ k ∈ disk J, g k := by
  apply Finset.sum_preimage
  intro k _ hk
  rwa [show k = 0 from by_contra (fun hn => hk (address_of_nonzero hn))]

end RealMode
end Kawasaki
