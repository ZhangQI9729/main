import Kawasaki.DerivativeSeries

/-! Fourier representation of every distribution, by convergence in the smooth test topology. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

def partialTest (s : Finset Frequency) (u : Spectrum) : Test :=
  ⟨trigSum s u,trigSum_smooth s u⟩

theorem jets_partialTest (s : Finset Frequency) (φ : Test) (m r : ℕ) :
    jets (partialTest s (fourierT φ.val)) m r =
      ∑ k ∈ s, jets (scaleTest (fourierT φ.val k) (basis k)) m r := by
  ext x : 1
  rw [ContinuousMap.sum_apply]
  have he : (fun z => (partialTest s (fourierT φ.val)).val (wrapT z)) =
      (fun z => ∑ k ∈ s, term φ k z) := by
    funext z
    exact trigSum_eval _ _ _
  change iteratedFDeriv ℝ m _ x.val = _
  rw [he,iteratedFDeriv_sum (f := term φ) (fun k _ => (term_smooth φ k).of_le (order_le m)),
    Finset.sum_apply]
  rfl

theorem partial_limit (φ : Test) :
    Tendsto (fun s => partialTest s (fourierT φ.val)) atTop (@nhds Test smoothTopology φ) := by
  refine test_limit.mpr fun m r => ?_
  simp_rw [jets_partialTest]
  exact jet_series φ m r

variable {L : Test → ℂ} (h : IsDistribution L)
include h

theorem IsDistribution.partial_sum (s : Finset Frequency) (u : Spectrum) :
    L (partialTest s u) = ∑ j ∈ s, L (basis j) * u j := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,show partialTest ∅ u = zeroTest from Subtype.ext (Finset.sum_empty (f := fun k => u k • charT k)),h.zero]
  | @insert i s hi ih =>
    have he : partialTest (insert i s) u = plusTest (scaleTest (u i) (basis i)) (partialTest s u) :=
      Subtype.ext (Finset.sum_insert hi)
    rw [he,h.add,h.smul,ih,Finset.sum_insert hi,mul_comm]

theorem IsDistribution.represents : ∃! u : TorusDist, u.action = L := by
  let u : TorusDist := ⟨fun k => L (basis (-k)),h.growth⟩
  have he : u.action = L := by
    letI : TopologicalSpace Test := smoothTopology
    funext φ
    have ht := (continuous_iff_continuousAt.mp h.continuous φ).tendsto.comp (partial_limit φ)
    change Tendsto (fun s => L (partialTest s (fourierT φ.val))) atTop (𝓝 (L φ)) at ht
    simp_rw [h.partial_sum] at ht
    change ∑' k, L (basis (- -k)) * fourierT φ.val k = L φ
    simp only [neg_neg]
    exact (show HasSum _ _ from ht).tsum_eq
  refine ⟨u,he,fun w hw => modes_inj ?_⟩
  funext k
  rw [← mode,← mode,he,hw]

end Kawasaki.TorusDist

