import Kawasaki.JumpTimes

/-! Exact recovery of arbitrary state-to-state jump sums
from sufficiently fine deterministic partitions, path by path. -/
open Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {a b : ℝ}

def gap (a b : ℝ) (n : ℕ) := (b-a)/((n:ℝ)+1)
def node (a b : ℝ) (n i : ℕ) := a + i * gap a b n

theorem gap_nonneg (hab : a ≤ b) (n : ℕ) : 0 ≤ gap a b n :=
  div_nonneg (sub_nonneg.mpr hab) (by positivity)

theorem gap_limit (a b : ℝ) : Tendsto (gap a b) atTop (𝓝 0) := by
  simpa [gap,mul_div_assoc'] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b-a)

@[simp] theorem node_zero (a b : ℝ) (n : ℕ) : node a b n 0 = a := by simp [node]
@[simp] theorem node_final (a b : ℝ) (n : ℕ) : node a b n (n+1) = b := by
  rw [node,gap,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
  ring

theorem node_sub (a b : ℝ) (n i : ℕ) :
    node a b n (i+1) - node a b n i = gap a b n := by simp [node]; ring

theorem node_mono (hab : a ≤ b) (n : ℕ) : Monotone (node a b n) :=
  monotone_nat_of_le_succ fun i => sub_nonneg.mp (by rw [node_sub]; exact gap_nonneg hab _)

theorem node_bounds (hab : a ≤ b) {n i : ℕ} (hi : i ∈ range (n+1)) :
    a ≤ node a b n i ∧ node a b n i ≤ node a b n (i+1) ∧ node a b n (i+1) ≤ b :=
  ⟨(node_zero a b n).symm.le.trans (node_mono hab _ (Nat.zero_le _)),node_mono hab _ (Nat.le_succ _),
    (node_mono hab _ (show i+1 ≤ n+1 from mem_range.mp hi)).trans_eq (node_final _ _ _)⟩

def timeSum (a b : ℝ) (n : ℕ) (F : ℝ → ℝ → ℝ) :=
  ∑ i ∈ range (n+1), F (node a b n i) (node a b n (i+1))

theorem timeSum_telescope (hab : a ≤ b) (n : ℕ) (F : ℝ → ℝ → ℝ)
    (hz : F a a = 0) (ha : ∀ s t, a ≤ s → s ≤ t → t ≤ b → F a t = F a s + F s t) :
    timeSum a b n F = F a b := by
  have he (i : ℕ) (hi : i ∈ range (n+1)) :
      F (node a b n i) (node a b n (i+1)) =
        F a (node a b n (i+1)) - F a (node a b n i) := by
    obtain ⟨hl,hm,hr⟩ := node_bounds hab hi
    rw [ha _ _ hl hm hr,add_sub_cancel_left]
  rw [timeSum,sum_congr rfl he,sum_range_sub (fun i => F a (node a b n i))]
  simp [hz]

namespace StepPath
variable {S : Type} {w : ℝ → S} (h : StepPath w)

theorem fine (hab : a ≤ b) :
    ∀ᶠ n in atTop, ∀ i ∈ range (n+1), ∀ x ∈ h.jumps (node a b n i) (node a b n (i+1)),
    ∀ y ∈ h.jumps (node a b n i) (node a b n (i+1)), x = y := by
  have he : ∀ᶠ n in atTop, ∀ x ∈ h.jumps a b, ∀ y ∈ h.jumps a b, x ≠ y → gap a b n < |x-y| := by
    refine (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    exact ((gap_limit a b).eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hxy)))).mono
      fun _ hn _ => hn
  filter_upwards [he] with n hn i hi x hx y hy
  obtain ⟨hl,_,hr⟩ := node_bounds hab hi
  by_contra hxy
  have ht := hn x (h.jumps_subset hl hr hx) y (h.jumps_subset hl hr hy) hxy
  apply ht.not_ge
  rw [← node_sub a b n i,abs_le]
  have hu := (h.mem_jumps.mp hx).1
  have hv := (h.mem_jumps.mp hy).1
  constructor <;> linarith

theorem total (hab : a ≤ b) (n : ℕ) (F : ℝ → ℝ) :
    timeSum a b n (fun s t => h.jumpSum s t F) = h.jumpSum a b F :=
  timeSum_telescope hab _ _ (h.jumpSum_same a F) (fun _ _ hl hm _ => h.jumpSum_add hl hm F)

theorem recover (hab : a ≤ b) (G : S → S → ℝ) (hg : ∀ x, G x x = 0) :
    ∀ᶠ n in atTop, timeSum a b n (fun s t => G (w s) (w t)) =
      h.jumpSum a b (fun r => G (h.pre r) (w r)) := by
  filter_upwards [h.fine hab] with n hn
  rw [← h.total hab n]
  exact sum_congr rfl fun i hi => (h.one_jump (node_bounds hab hi).2.1 (hn i hi) G hg).symm

theorem endpoint_le (hab : a ≤ b) (G : S → S → ℝ) (hg : ∀ x, G x x = 0)
    {M : ℝ} (hp : 0 ≤ M) (hb : ∀ x y, |G x y| ≤ M) :
    |G (w a) (w b)| ≤ h.jumpSum a b (fun _ => M) := by
  rcases (h.jumps a b).eq_empty_or_nonempty with hz|⟨t,ht⟩
  · simp [jumpSum,hz,h.constant hab hz,hg]
  exact (hb _ _).trans (single_le_sum (f := fun _ => M) (fun _ _ => hp) ht)

theorem partition_le (hab : a ≤ b) (G : S → S → ℝ) (hg : ∀ x, G x x = 0)
    {M : ℝ} (hp : 0 ≤ M) (hb : ∀ x y, |G x y| ≤ M) (n : ℕ) :
    |timeSum a b n (fun s t => G (w s) (w t))| ≤ h.jumpSum a b (fun _ => M) := by
  rw [← h.total hab n]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
    h.endpoint_le (node_bounds hab hi).2.1 G hg hp hb)

end StepPath
end Kawasaki.JumpSystem

