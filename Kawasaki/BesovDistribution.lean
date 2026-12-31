import Kawasaki.BesovIsometry
import Kawasaki.DistributionField

/-! Bounded blocks determine unique classical distributions and exhaust the full Besov class. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} (H : Cutoff ρ) (s : ℝ)

namespace TorusDist

def fromFull (v : Full ρ s) : TorusDist := fromModes (fullModes s v)

include H in
theorem modes_full (v : Full ρ s) : (fromFull s v).modes = fullModes s v := by
  have he := (full_norm H s v (norm_nonneg _)).mp le_rfl
  obtain ⟨x,hx,_⟩ := weaker_little H he (by positivity : 0 < |s|+1)
  have h : 0 ≤ -(s-(|s|+1)) := by linarith [le_abs_self s]
  have hh : ∃ r, 0 ≤ r ∧ fullModes s v ∈ Set.range (coeff H (-r)) :=
    ⟨_,h,by rw [neg_neg]; exact ⟨x,hx⟩⟩
  obtain ⟨r,hr,y,hy⟩ := hh
  unfold fromFull
  rw [← hy]
  exact modes_little H hr y

include H in
theorem fromFull_injective : Function.Injective (fromFull (ρ := ρ) s) := by
  intro v w he
  obtain ⟨u,hu⟩ := v.property
  obtain ⟨z,hz⟩ := w.property
  have hh := congrArg modes he
  rw [modes_full H,modes_full H,full_recover H _ hu,full_recover H _ hz] at hh
  subst z
  apply Subtype.ext
  apply DFunLike.coe_injective
  funext ⟨j,x⟩
  exact DFunLike.congr_fun ((hu j).trans (hz j).symm) x

include H in
theorem fromFull_range (x : TorusDist) :
    x ∈ Set.range (fromFull (ρ := ρ) s) ↔ ∃ C : ℝ, BesovBound ρ s x.modes C := by
  rw [← full_range H s]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,(modes_full H s v).symm⟩
  rintro ⟨v,hv⟩
  exact ⟨v,modes_inj ((modes_full H s v).trans hv)⟩

end TorusDist

end Kawasaki

