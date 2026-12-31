import Kawasaki.EnergyWaveBounds

/-! Testing the high cutoff cube against a single low multiplier. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

def gamma (ρ : Plane → ℝ) (n : ℕ) (p q : Phase) :=
  4 * (gradAt ρ n p + gradAt ρ n q)

def mixedGap (ρ : Plane → ℝ) (m n : ℕ) (p q : Phase) :=
  (√(fourthAt ρ n p)+√(fourthAt ρ n q))*√(fourthGap ρ m n (p-q))

def crossWork (ρ : Plane → ℝ) (D M χ : ℝ) (m n : ℕ) (p q : Phase) :=
  -2*χ*∑ i ∈ cut (2*m), component ρ m (p-q) i *
    (cubicAt ρ D M n i p - cubicAt ρ D M n i q)

theorem gamma_nn (ρ : Plane → ℝ) (n : ℕ) (p q : Phase) : 0 ≤ gamma ρ n p q :=
  mul_nonneg (by norm_num) (add_nonneg (grad_nn _ _) (grad_nn _ _))

theorem slice_gamma (ρ : Plane → ℝ) (n : ℕ) (p q : Phase) :
    one (slice ρ n p + slice ρ n q)^2 ≤ gamma ρ n p q := by
  have he (a b : RealMode → ℝ) :
      waves (2*n) (quadN n) a + waves (2*n) (quadN n) b = waves (2*n) (quadN n) (a+b) := by
    funext k; simp [waves,series,add_mul,Finset.sum_add_distrib]
  rw [slice,slice,he]
  apply (one_le_grad (by unfold quadN; omega) _).trans
  rw [gamma,show (4:ℝ) = 2*2 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left (grad_add _ _ _) (by norm_num)

theorem crossWork_eq (H : Cutoff ρ) (h : m ≤ n) (D M χ : ℝ) (p q : Phase) :
    let V := smoothVariance ρ D n
    crossWork ρ D M χ m n p q = -2*χ*dot (liftLow ρ m n (p-q))
      (poly 3 V (gridAt ρ M n p)-poly 3 V (gridAt ρ M n q)) := by
  intro V
  rw [liftLow,dot_waves (by unfold quadN; omega),spec_sub,gridAt,gridAt,show V = _ from rfl,
    nodes_wick H (spectrum_real _ _) (by unfold quadN; omega),
    nodes_wick H (spectrum_real _ _) (by unfold quadN; omega)]
  simp only [read_sub,crossWork,cubicAt]

theorem crossWork_le (hd : Dual ρ C) (hn : 0 < ν) (hc : 0 < χ) (hm : 0 < m)
    (h : 2*m ≤ n) (hz : RealAt M z) (D : ℝ) (p q : Phase) :
    crossWork ρ D M χ m n p q ≤
      ν/16*(12*gradAt ρ n (p-q) + 3*penalty (threshold C ν χ) (fieldSize z)
        (powerSize χ D n z) (gamma ρ n (p-loc z) (q-loc z))*‖p-q‖^2) +
      2*χ*mixedGap ρ m n (p-loc z) (q-loc z) := by
  have h' : m ≤ n := by omega
  have hn' : 0 < n := by omega
  have hg : one ((gridAt ρ M n p-valGrid n (quadN n) z)+
      (gridAt ρ M n q-valGrid n (quadN n) z))^2 ≤ gamma ρ n (p-loc z) (q-loc z) := by
    rw [show valGrid n (quadN n) z = gridAt ρ M n (loc z) by rw [gridAt,loc_spec hz]; rfl,
      gridAt_diff H hn',gridAt_diff H hn']
    exact slice_gamma _ _ _ _
  have hu : size ρ (poly 2 (smoothVariance ρ D n) (valGrid n (quadN n) z)) ≤
      powerSize χ D n z := by
    rw [powerSize,if_neg hc.ne']
    exact size_poly (by unfold quadN; omega) hz.2 D
  obtain ⟨hi,hi',he⟩ := interpolate H hm h' (p-q)
  rw [crossWork_eq H h']
  apply (hd.mixed_work hn hc.le (by unfold quadN; omega) (gridAt_diff H hn' M p q).symm
    rfl (size_val hn' (by unfold quadN; omega) hz.2) hu hg (sq_nonneg ‖p-q‖) hi hi' he).trans
  refine add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (three_grad H hm h (p-q)) le_rfl) (by positivity)) (le_of_eq ?_)
  rw [show valGrid n (quadN n) z = gridAt ρ M n (loc z) by rw [gridAt,loc_spec hz]; rfl,
    gridAt_diff H hn',gridAt_diff H hn',mixedGap,sub_sub_sub_cancel_right,
    ← offsetWave_sq H hm h',fourthAt,fourthAt,sqrt_sq (two_nonneg _),sqrt_sq (two_nonneg _)]
  rfl

end Kawasaki.Energy

