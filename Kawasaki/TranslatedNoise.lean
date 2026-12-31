import Kawasaki.MixedProjection

/-! e:herm. Shift the noise by the deterministic sector mean. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
variable {u v b L : ℝ}

def translated (K : Kac (Grid N)) (δ : ℝ) (m : ℤ) (w : State N) (x : Grid N) :=
  (m:ℝ) / Fintype.card (Grid N) / δ + noise K δ w x

theorem translated_eq (K : Kac (Grid N)) (δ : ℝ) (hm : mag w.1 = m) :
    K.rescaled δ w.1 = w.2 + translated K δ m w := by
  funext x
  simp only [translated,noise,fluct,Refresh.field,spinMean,hm,Kac.rescaled,Pi.add_apply]
  ring

def wickSize (ρ : Plane → ℝ) (s C : ℝ) (z : Grid N → ℝ) :=
  1 + gn ρ s z + gn ρ s (wick C 2 z) + gn ρ s (wick C 3 z)

theorem wickSize_one (ρ : Plane → ℝ) (s C : ℝ) (z : Grid N → ℝ) :
    1 ≤ wickSize ρ s C z := by
  unfold wickSize
  linarith [gn_pos ρ s z,gn_pos ρ s (wick C 2 z),gn_pos ρ s (wick C 3 z)]

namespace Ensemble
variable (S : Ensemble)

def Zm (n : ℕ) := translated (S.K n) (S.δ n) (S.m n)

theorem shifted (H : Cutoff ρ) (hs : 0 < s) (hq : q ≤ 3) :
    GridMom atTop S.P ρ (-s) (fun n w => wick (S.C n) q (S.Zm n w)) := by
  let F (j n : ℕ) (w : State (S.size n)) (x : Grid (S.size n)) :=
    (q.choose j:ℝ) * (S.M n^(q-j) * S.W j n w x)
  have he (j : ℕ) (hj : j ∈ range (q+1)) : GridMom atTop S.P ρ (-s) (F j) := by
    rw [mem_range] at hj
    exact ((S.noise_mom H hs (by omega : j ≤ 3)).scale
      (x := fun n => S.M n^(q-j)) (S.mean.pow _)).mul_const _
  apply (GridMom.sum _ he).congr
  refine Eventually.of_forall fun n => ae_of_all _ fun w => ?_
  funext x
  change Kawasaki.H q (S.M n+S.Z n w x) (S.C n) = _
  rw [H_shift,sum_apply]
  simp only [F,W,wick,mul_assoc]

theorem shifted_size (H : Cutoff ρ) (hs : 0 < s) :
    Moments atTop S.P (fun n w => wickSize ρ (-s) (S.C n) (S.Zm n w)) :=
  ((Moments.add (Moments.const 1) (S.shifted H hs (by decide : 1 ≤ 3))).add
    (S.shifted H hs (by decide : 2 ≤ 3))).add (S.shifted H hs (by decide : 3 ≤ 3))

end Ensemble
end Kawasaki.Auxiliary
