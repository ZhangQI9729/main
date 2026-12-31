import Kawasaki.EnergyNodes

/-! Cutoff energies of a difference, with the affinely fixed mean removed. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}

def RealAt (M : ℝ) (x : Rough H) := data x 0 = (M:ℂ) ∧ RealSpectrum (data x)
def mSq (J : ℕ) (x : Rough H) := mass (2*J) (project J x)
def gradient (J : ℕ) (x : Rough H) := grad (2*J) (project J x)
def normSq (J : ℕ) (x : Rough H) := ∑ i ∈ cut (2*J), project J x i ^ 2
def quadN (J : ℕ) := 16+6*J
def quartic (J : ℕ) (x : Rough H) :=
  let w := waves (2*J) (quadN J) (project J x)
  two (w*w)^2

theorem mSq_nn (J : ℕ) (x : Rough H) : 0 ≤ mSq J x := mass_nn _ _
theorem gradient_nn (J : ℕ) (x : Rough H) : 0 ≤ gradient J x := grad_nn _ _
theorem quartic_nn (J : ℕ) (x : Rough H) : 0 ≤ quartic J x := sq_nonneg _

theorem val_sub (hJ : 0 < J) (hx : RealAt M x) (hy : RealAt M y) (N : ℕ) :
    valGrid J N x - valGrid J N y = waves (2*J) N (project J (x-y)) := by
  rw [project,data_sub]
  exact nodes_diff H hJ hx.2 hx.1 hy.2 hy.1 N

theorem projected_pair (hJ : 0 < J) (hN : 2*J ≤ N) (hx : RealAt M x) (hy : RealAt M y)
    (hf : RealSpectrum (data f)) (hg : RealSpectrum (data g)) :
    dot (valGrid J N x - valGrid J N y) (valGrid J N f - valGrid J N g) =
      ∑ i ∈ cut (2*J), project J (x-y) i * project J (f-g) i := by
  rw [val_sub hJ hx hy,dot_waves hN,spec_sub,spec_val hJ hN hf,spec_val hJ hN hg,project_sub J f g]
  have he (u : Rough H) : read (data (approx J u)) = project J u := by
    rw [approx,data,smooth_coeff H _ (by positivity : (0:ℝ) < J),row_read H]; rfl
  exact Finset.sum_congr rfl fun _ _ => by rw [read_sub,he,he]; rfl

theorem grad_add (n : ℕ) (p q : RealMode → ℝ) :
    grad n (p+q) ≤ 2*(grad n p + grad n q) := by
  rw [grad,grad,grad,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p i-q i)]) (rate_pos _).le

theorem sum_control (hJ : 0 < J) (hN : 2*J ≤ N) (hx : RealAt M x) (hy : RealAt M y)
    (hz : RealAt M z) :
    one ((valGrid J N x - valGrid J N z)+(valGrid J N y - valGrid J N z))^2 ≤
      4 * (gradient J (x-z) + gradient J (y-z)) := by
  rw [val_sub hJ hx hz,val_sub hJ hy hz]
  have he (p q : RealMode → ℝ) :
      waves (2*J) N p + waves (2*J) N q = waves (2*J) N (p+q) := by
    funext k; simp [waves,series,add_mul,Finset.sum_add_distrib]
  rw [he]
  apply (one_le_grad hN _).trans
  rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left (grad_add _ _ _) (by norm_num)

theorem grid_work (h : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hJ : 0 < J) (hx : RealAt M x) (hy : RealAt M y) (hz : RealAt M z)
    (hf : RealSpectrum (data f)) (hg : RealSpectrum (data g)) (hG : 0 ≤ G)
    (he : z = y ∨ 4 * (gradient J (x-z) + gradient J (y-z)) ≤ G) (A D : ℝ) :
    let N := quadN J
    let V := smoothVariance ρ D J
    (-ν)*gradient J (x-y) + A*normSq J (x-y) -
        χ*(∑ i ∈ cut (2*J), project J (x-y) i * project J (f-g) i) +
      ν/2*gradient J (x-y) + χ/4*quartic J (x-y) ≤
      Energy.factor C ν A χ (size ρ (valGrid J N z)) (size ρ (poly 2 V (valGrid J N z))) G *
        mSq J (x-y) + loss C ν χ * size ρ (defect D J N x f - defect D J N y g)^2 := by
  let N := quadN J
  let X := valGrid J N x
  let Y := valGrid J N y
  let Z := valGrid J N z
  let p := project J (x-y)
  have hN : 2*J ≤ N := by unfold N quadN; omega
  have hw : waves (2*J) N p = X-Y := (val_sub hJ hx hy N).symm
  have hv : (X-Z)+(Y-Z) = waves (2*J) N p ∨ one ((X-Z)+(Y-Z))^2 ≤ G := by
    rcases he with he|he
    · left; rw [hw,show Z = Y by rw [show Z = valGrid J N z from rfl,he],sub_self,add_zero]
    exact Or.inr ((sum_control hJ hN hx hy hz).trans he)
  let r := defect D J N x f - defect D J N y g
  let V := smoothVariance ρ D J
  have hb := h.coercive hn hc (by unfold N quadN; omega : 16 ≤ N)
    hw (show (X-Z)+(Y-Z) = _ from rfl) hG (mass_nn _ _) (waves_interp hN p) hv
    (one_le_grad hN p) V A r
  have hr : poly 3 V X - poly 3 V Y + r = valGrid J N f - valGrid J N g := by
    unfold r defect X Y V; abel
  rw [hr,waves_two hN,hw,projected_pair hJ hN hx hy hf hg,← hw] at hb
  exact hb

end Kawasaki.Energy

