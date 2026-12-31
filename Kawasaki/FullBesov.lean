import Kawasaki.SmoothClosure
import Kawasaki.BlockOperator

/-! The large Besov space consists exactly of bounded compatible weighted blocks. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} (H : Cutoff ρ) (s : ℝ)

def rawBlock (j : ℕ) (v : BlockSpace) : C(Torus,ℂ) :=
  ⟨fun x => v (j,x),v.continuous.comp (continuous_const.prodMk continuous_id)⟩

def fullModes (v : BlockSpace) : Spectrum := fun k =>
  ∑ j ∈ range (modeLevel k + 1), (dyadicWeight (-s) j : ℂ) * fourierT (rawBlock j v) k

theorem rawBlock_cont (j : ℕ) : Continuous (rawBlock j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : BlockSpace × Torus => p.1 (j,p.2)
  exact continuous_eval.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

theorem fullModes_cont : Continuous (fullModes s) :=
  continuous_pi fun k => continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((fourierT_cont k).comp (rawBlock_cont j))

def full (ρ : Plane → ℝ) (s : ℝ) : Submodule ℂ BlockSpace where
  carrier := {v | ∃ u : Spectrum, ∀ j, rawBlock j v = (dyadicWeight s j : ℂ) • block ρ j u}
  zero_mem' := by
    refine ⟨0,fun j => ?_⟩
    ext
    simp [rawBlock,block,trigSum_eval]
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u+v,fun j => ?_⟩
    change rawBlock j x + rawBlock j y = _
    rw [block_add,hu,hv]
    ext
    simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,mul_add]
  smul_mem' := by
    rintro c x ⟨u,hu⟩
    refine ⟨c • u,fun j => ?_⟩
    change c • rawBlock j x = _
    rw [hu,smul_comm]
    congr 1
    ext
    simp only [ContinuousMap.smul_apply,smul_eq_mul,block,trigSum_eval,Pi.smul_apply,mul_sum]
    exact sum_congr rfl fun k _ => by ring

abbrev Full (ρ : Plane → ℝ) (s : ℝ) := ↥(full ρ s)

include H in
theorem full_recover {v : BlockSpace} {u : Spectrum}
    (he : ∀ j, rawBlock j v = (dyadicWeight s j : ℂ) • block ρ j u) : fullModes s v = u := by
  funext k
  refine Eq.trans ?_ (H.coeff_recover u (modeLevel k) (modeLevel_covers k))
  refine sum_congr rfl fun j _ => ?_
  rw [he,fourierT_smul,← mul_assoc,← Complex.ofReal_mul,
    weight_neg,inv_mul_cancel₀ (weight_pos s j).ne',Complex.ofReal_one,one_mul]

include H in
theorem full_closed : IsClosed (full ρ s : Set BlockSpace) := by
  have he : (full ρ s : Set BlockSpace) = ⋂ j, {v |
      rawBlock j v = (dyadicWeight s j : ℂ) • block ρ j (fullModes s v)} := by
    ext v
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    constructor
    · rintro ⟨u,hu⟩
      rw [full_recover H s hu]
      exact hu
    intro hv
    exact ⟨fullModes s v,hv⟩
  rw [he]
  exact isClosed_iInter fun j => isClosed_eq (rawBlock_cont j)
    (((block_cont ρ j).comp (fullModes_cont s)).const_smul _)

end Kawasaki

