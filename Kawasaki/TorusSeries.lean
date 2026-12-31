import Kawasaki.ExtGrid

/-! Identify the ℤ × ℤ Fourier coordinates with the product-circle basis.
This gives inversion, uniqueness and continuous Parseval in the conventions
used for the grid. -/
open MeasureTheory UnitAddTorus Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki

def coordEquiv : Frequency ≃ (Fin 2 → ℤ) where
  toFun := coord
  invFun f := (f 0,f 1)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))

theorem fourierT_eq (f : C(Torus,ℂ)) (k : Frequency) :
    fourierT f k = mFourierCoeff f (coordEquiv k) := by
  simp only [fourierT, mFourierCoeff, mFourier_neg, smul_eq_mul]
  exact integral_congr_ae (ae_of_all _ fun v => mul_comm _ _)

theorem fourierT_inversion (f : C(Torus,ℂ)) (hf : Summable (fourierT f)) :
    HasSum (fun k => fourierT f k • charT k) f := by
  have ht : Summable (mFourierCoeff f) :=
    coordEquiv.summable_iff.mp (by rw [show mFourierCoeff f ∘ coordEquiv = fourierT f from
      funext fun k => (fourierT_eq f k).symm]; exact hf)
  simp only [fourierT_eq]
  exact coordEquiv.hasSum_iff.mpr (hasSum_mFourier_series_of_summable ht)

theorem finite_inversion {f : C(Torus,ℂ)} {S : Finset Frequency} (hs : covers S (fourierT f)) :
    trigSum S (fourierT f) = f := by
  have ht := fourierT_inversion f (summable_of_ne_finset_zero hs)
  exact (hasSum_sum_of_ne_finset_zero (s := S) (f := fun k => fourierT f k • charT k)
    (fun k hk => by ext v; simp [hs k hk])).unique ht

theorem fourierT_injective : Function.Injective fourierT := by
  intro f g he
  have hz : covers ∅ (fourierT (f-g)) := fun k _ => by rw [fourierT_sub,he,sub_self]
  have ht := finite_inversion hz
  rw [trigSum,sum_empty] at ht
  exact sub_eq_zero.mp ht.symm

theorem parseval_torus (f : C(Torus,ℂ)) :
    HasSum (fun k => ‖fourierT f k‖^2) (∫ v, ‖f v‖^2 ∂haarTorus) := by
  have ht := hasSum_sq_mFourierCoeff (d := Fin 2) (ContinuousMap.toLp 2 volume ℂ f)
  have he : (∫ v, ‖(ContinuousMap.toLp 2 volume ℂ f) v‖^2) = ∫ v, ‖f v‖^2 ∂haarTorus := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume f] with v hv
    rw [hv]
  simp only [mFourierCoeff_toLp] at ht
  rw [he] at ht
  simp only [fourierT_eq]
  exact coordEquiv.hasSum_iff.mpr ht

theorem fourierT_mul_trig (S : Finset Frequency) (u : Spectrum) (g : C(Torus,ℂ)) (k : Frequency) :
    fourierT (trigSum S u * g) k = ∑ l ∈ S, u l * fourierT g (k-l) := by
  have he (v : Torus) : trigSum S u v * g v * conj (charT k v) =
      ∑ l ∈ S, u l * (g v * conj (charT (k-l) v)) := by
    rw [trigSum_eval,sum_mul,sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [sub_eq_add_neg,charT_add,charT_neg,map_mul,starRingEnd_self_apply]
    ring
  simp only [fourierT, ContinuousMap.mul_apply,he]
  rw [integral_finset_sum _ (fun l _ => (fourier_integrable g (k-l)).const_mul (u l))]
  simp only [integral_const_mul]

end Kawasaki
