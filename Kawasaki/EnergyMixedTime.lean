import Kawasaki.EnergyTimeSums

/-! An integrable majorant for products of two H¹ factors and a continuous rough path. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {a d : ℝ} {φ₁ : ℕ → ℕ}
variable {F : ℕ → Paths H T} {U : Paths H T}

theorem FiniteEnergy.hSize_int (hx : FiniteEnergy ht ρ χ X) (M : ℝ) :
    Integrable (fun t => hSize M (unfoldPath ht X t)^2) (timeLaw T) := by
  simp only [hSize_sq]
  exact ((integrable_const _).add (hx.2.1.const_mul _)).const_mul _

def mixedPath (ht : 0 ≤ T) (M L : ℝ) (i : RealMode) (X Y : Trajectory T) (U : Paths H T)
    (s : ℝ) := mixedRead M L i (unfoldPath ht X s) (unfoldPath ht Y s) (extend ht U s)

def mixedSequence (ht : 0 ≤ T) (M L : ℝ) (i : RealMode) (X Y : Trajectory T)
    (φ : ℕ → ℕ) (F : ℕ → Paths H T) (n : ℕ) (s : ℝ) := mixedAt ρ M L (φ n) i
      (unfoldPath ht X s) (unfoldPath ht Y s) (data (extend ht (F n) s))

theorem mixedSequence_cont (ht : 0 ≤ T) (M L : ℝ) (i : RealMode) (X Y : Trajectory T)
    (φ : ℕ → ℕ) (F : ℕ → Paths H T) (n : ℕ) :
    Continuous (mixedSequence ht M L i X Y φ F n) :=
  mixedAt_cont (unfold_cont ht X) (unfold_cont ht Y)
    ((data_cont H).comp (extend_cont ht (F n))) ρ M L _ i

theorem mixed_time (hx : FiniteEnergy ht ρ χ X) (hy : FiniteEnergy ht ρ χ Y)
    (hφ : Tendsto φ atTop atTop) (hf : ∀ n t, RealSpectrum (data (F n t)))
    (hu : ∀ t, RealSpectrum (data (U t))) (hl : Tendsto F atTop (𝓝 U))
    (M L : ℝ) (i : RealMode) :
    TimeLimit T (mixedSequence ht M L i X Y φ F) (mixedPath ht M L i X Y U) := by
  obtain ⟨C,h⟩ := test_bound H
  have hb : Tendsto (fun n => ‖F n‖) atTop (𝓝 ‖U‖) :=
    (continuous_norm.tendsto U).comp hl
  obtain ⟨K,hK⟩ := hb.bddAbove_range
  refine TimeLimit.of_bound (fun n => time_int (mixedSequence_cont _ _ _ _ _ _ _ _ _) T)
    (((hx.hSize_int M).add (hy.hSize_int L)).const_mul (mixedCost H C i * K)) ?_ ?_
  · filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with n hn
    filter_upwards [hx.1,hy.1] with t hp hq
    have hh := h.mixed hp hq (hf n (DPath.point ht t)) hn M L i
    have hk := ((F n).norm_coe_le_norm (DPath.point ht t)).trans (hK (mem_range_self n))
    apply hh.trans
    rw [mul_assoc (mixedCost H C i * _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (h.mixed_nonneg H i))
      (by simp only [Pi.add_apply]; nlinarith [sq_nonneg (hSize M (unfoldPath ht X t) - hSize L (unfoldPath ht Y t))])
      (mul_nonneg (hSize_nonneg _ _) (hSize_nonneg _ _))
      (mul_nonneg (h.mixed_nonneg _ _) (le_trans (norm_nonneg _) hk))
  filter_upwards [hx.1,hy.1] with t hp hq
  let j := DPath.point ht t
  exact mixed_stable hp hq (hu j) (Eventually.of_forall fun n => hf n j)
    (((continuous_eval_const j).tendsto U).comp hl) hφ M L i

end Kawasaki.Energy

