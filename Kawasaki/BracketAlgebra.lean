import Kawasaki.MartingaleIncrement

/-! Bilinearity of deterministic covariations. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W}
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
variable {N : ℝ → W → ℝ} {d : ℝ}
namespace SquareMartingale

theorem add (h : SquareMartingale P 𝓕 T M) (g : SquareMartingale P 𝓕 T N) :
    SquareMartingale P 𝓕 T (M+N) where
  zero := by simp [h.zero,g.zero]
  cont := by filter_upwards [h.cont,g.cont] with w hw gw; exact hw.add gw
  mart := Martingale.add h.mart g.mart
  square t ht := ((h.lp ht).add (g.lp ht)).integrable_sq

theorem smul (h : SquareMartingale P 𝓕 T M) (r : ℝ) :
    SquareMartingale P 𝓕 T (r • M) where
  zero := by simp [h.zero]
  cont := by filter_upwards [h.cont] with w hw; exact continuousOn_const.mul hw
  mart := Martingale.smul r h.mart
  square t ht := ((h.lp ht).const_mul r).integrable_sq

theorem null (P : Measure W) (𝓕 : Filtration ℝ m) (T : ℝ) :
    SquareMartingale P 𝓕 T 0 where
  zero := rfl
  cont := ae_of_all _ fun _ => continuousOn_const
  mart := martingale_zero ℝ 𝓕 P
  square t _ := by simp

end SquareMartingale

namespace LinearBracket

theorem zero_left (h : SquareMartingale P 𝓕 T L) : LinearBracket P 𝓕 T 0 L 0 := by
  refine ⟨SquareMartingale.null _ _ _,h,?_⟩
  rw [show corrected 0 L 0 = 0 by ext; simp [corrected]]
  exact martingale_zero ℝ 𝓕 P

theorem symm (h : LinearBracket P 𝓕 T M L c) : LinearBracket P 𝓕 T L M c := by
  refine ⟨h.right,h.left,?_⟩
  rw [show corrected L M c = corrected M L c by ext; simp [corrected,mul_comm]]
  exact h.product

theorem add_left (h : LinearBracket P 𝓕 T M L c) (g : LinearBracket P 𝓕 T N L d) :
    LinearBracket P 𝓕 T (M+N) L (c+d) := by
  refine ⟨h.left.add g.left,h.right,?_⟩
  rw [show corrected (M+N) L (c+d) = corrected M L c + corrected N L d by
    ext; simp only [corrected,Pi.add_apply]; ring]
  exact Martingale.add h.product g.product

theorem smul_left (h : LinearBracket P 𝓕 T M L c) (r : ℝ) :
    LinearBracket P 𝓕 T (r • M) L (r*c) := by
  refine ⟨h.left.smul r,h.right,?_⟩
  rw [show corrected (r • M) L (r*c) = r • corrected M L c by
    ext; simp only [corrected,Pi.smul_apply,smul_eq_mul]; ring]
  exact Martingale.smul r h.product

theorem rescale (h : LinearBracket P 𝓕 T M L c) (r s : ℝ) :
    LinearBracket P 𝓕 T (r • M) (s • L) (r*(s*c)) :=
  (h.symm.smul_left s).symm.smul_left r

theorem sum_left {ι : Type} {Y : ι → ℝ → W → ℝ} {v : ι → ℝ}
    (h : ∀ i, LinearBracket P 𝓕 T (Y i) L (v i)) (g : SquareMartingale P 𝓕 T L)
    (S : Finset ι) : LinearBracket P 𝓕 T (∑ i ∈ S, Y i) L (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero_left g
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add_left ih

end LinearBracket
end Kawasaki
