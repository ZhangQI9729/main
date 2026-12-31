import Kawasaki.EnergyControlledWork

/-! A pathwise Gronwall bound for two finite-mode solutions under an arbitrary finite-energy shift. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
variable {k : Frequency} {j m : ℕ} {U : Spectrum}
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}
variable {r₀ : ℝ} {S : Set ℝ}
variable {z : Phase} {v : Noise T} {l : Window T}
variable {b : ℝ → Phase}


def fixedFactor (ρ : Plane → ℝ) (D ν A χ T : ℝ) (n : ℕ) :=
  exp (T*(fixedGrowth ρ D ν A χ n + 1))

theorem fixedGrowth_nn (ρ : Plane → ℝ) (D A χ : ℝ) (n : ℕ) (hν : 0 < ν) :
    0 ≤ fixedGrowth ρ D ν A χ n := by unfold fixedGrowth; positivity

theorem Galerkin.controlled_growth (hx : Galerkin ht ρ D M ν A χ n p v X)
    (hy : Galerkin ht ρ D M ν A χ n q w Y) (H : Cutoff ρ) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 ≤ χ) (hb : MemLp b 2 (timeLaw T)) (hw : Adds w v b) (s : Window T) :
    ‖X s - Y s‖^2 ≤ fixedFactor ρ D ν A χ T n * (‖p-q‖^2 + action s.val b) := by
  have he := hx.controlled_balance hy H hn hb hw
  have hk := fixedGrowth_nn ρ D A χ n hν
  have hg := (he.restrict s.property.2).gronwall s.property.1
    (integrable_const (fixedGrowth ρ D ν A χ n + 1)) (fun _ => by positivity)
    ((action_int hb).mono_measure (time_le s.property.2)) (fun _ => sq_nonneg _)
    (ae_of_all _ fun t => by
      rw [unfold_sub]
      have ha : InBand n (unfoldPath ht X t) := hx.band _
      have hu : InBand n (unfoldPath ht Y t) := hy.band _
      refine (add_le_add (band_monotone H hn ha hu hν hc D M A) (controlWork_le _ _ _)).trans_eq ?_
      ring)
  rw [unfold_eq,unfold_at ht _ (left_mem_Icc.mpr ht),ContinuousMap.sub_apply,ContinuousMap.sub_apply,
    hx.start,hy.start,diskPhase_sub] at hg
  have hu : 0 ≤ action s.val b := accum_nonneg (fun _ => sq_nonneg _) s.val
  have he' : accum (fun _ => fixedGrowth ρ D ν A χ n + 1) s.val =
      s.val*(fixedGrowth ρ D ν A χ n + 1) := time_const s.property.1 _
  rw [he'] at hg
  exact hg.trans (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right s.property.2
    (by positivity))) (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (diskPhase_norm n (p-q)) 2)
      le_rfl) (add_nonneg (sq_nonneg _) hu) (exp_pos _).le)

end Kawasaki.Energy

