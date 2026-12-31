import Kawasaki.SmoothingWeight

/-! A sequence of joint auxiliary laws at a fixed time. The spin
marginal of each good law is exactly canonical. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh Chaos

abbrev iter : Filter (ℕ × ℕ) := atTop.curry atTop

theorem iter_snd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) iter atTop :=
  fun _ h => eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)

theorem iter_fst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) iter atTop :=
  fun u h => eventually_curry_iff.mpr ((show ∀ᶠ i in (atTop : Filter ℕ), i ∈ u from h).mono
    fun _ hi => Eventually.of_forall fun _ => hi)

structure Ensemble where
  size : ℕ → ℕ
  K : ∀ n, Kac (Grid (size n))
  β : ℕ → ℝ
  m : ℕ → ℤ
  d : ℝ
  c : ℝ
  B : ℝ
  r : ℝ
  L : ℝ
  κ : ℝ
  P : ∀ n, Measure (State (size n))
  [prob : ∀ n, IsProbabilityMeasure (P n)]
  hn : Tendsto size atTop atTop
  hd : 0 < d
  hc : 0 < c
  hB : 1 ≤ B
  hL : 0 < L
  scale : ∀ᶠ n in atTop, Critical (K n) (β n) (fluctScale d (1/2) (mesh (size n)))
    (amplitude d (1/2) (mesh (size n))) (m n) c B (d^4) r ((K n).counterterm d (1/2))
  law : ∀ᶠ n in atTop, Rough (K n) (β n) (fluctScale d (1/2) (mesh (size n)))
    (amplitude d (1/2) (mesh (size n))) (m n) B (d^4) r (P n)
  smooth : ∀ᶠ n in atTop, Smoothing (K n) (fluctScale d (1/2) (mesh (size n))) L
  cutoff : ∀ {ρ : Plane → ℝ}, Cutoff ρ → ∀ J : ℕ, 0 < J →
    Tendsto (fun n => cutVar (K n) (fluctScale d (1/2) (mesh (size n))) ρ J)
      atTop (𝓝 (smoothVariance ρ κ J))

attribute [instance] Ensemble.prob

namespace Ensemble
variable (S : Ensemble) {ρ : Plane → ℝ} {s t : ℝ} {q p j J n : ℕ}

def D := S.d^4
def δ (n : ℕ) := amplitude S.d (1/2) (mesh (S.size n))
def Q (n : ℕ) := fluctScale S.d (1/2) (mesh (S.size n))
def C (n : ℕ) := (S.K n).counterterm S.d (1/2)
def M (n : ℕ) := (S.m n:ℝ) / Fintype.card (Grid (S.size n)) / S.δ n
def X (n : ℕ) (w : State (S.size n)) := (S.K n).rescaled (S.δ n) w.1
def Z (n : ℕ) := noise (S.K n) (S.δ n)
def Y (n : ℕ) (w : State (S.size n)) := w.2
def W (q n : ℕ) (w : State (S.size n)) := wick (S.C n) q (S.Z n w)
def U (n : ℕ) (w : State (S.size n)) (x : Grid (S.size n)) := S.M n + S.Y n w x
def joint (i : ℕ × ℕ) := S.P i.2
instance (i : ℕ × ℕ) : IsProbabilityMeasure (S.joint i) := S.prob _

theorem hD : 0 < S.D := pow_pos S.hd _
theorem pos : 0 < S.B := zero_lt_one.trans_le S.hB

theorem scales : ∀ᶠ n in atTop, Critical (S.K n) (S.β n) (S.Q n)
    (S.δ n) (S.m n) S.c S.B S.D S.r (S.C n) := S.scale

theorem laws : ∀ᶠ n in atTop, Rough (S.K n) (S.β n) (S.Q n)
    (S.δ n) (S.m n) S.B S.D S.r (S.P n) := S.law

theorem mean : Moments atTop S.P (fun n _ => S.M n) :=
  Moments.bound (t := S.B) (S.scales.mono fun _ h => h.mass)

theorem split : ∀ᶠ n in atTop, ∀ᵐ w ∂S.P n, S.X n w = S.U n w + S.Z n w := by
  filter_upwards [S.laws] with n h
  filter_upwards [h.sector] with w hw
  funext x
  simp only [X,U,Z,Y,noise,fluct,field,spinMean,M,hw,Kac.rescaled,Pi.add_apply]
  ring

theorem var_diff {Ψ : ℕ → Plane → ℝ} (G : ∀ j, Cutoff (Ψ j)) :
    Tendsto (fun i : ℕ × ℕ => cutVar (S.K i.2) (S.Q i.2) (Ψ i.1) i.1 - smoothVariance (Ψ i.1) S.κ i.1)
      iter (𝓝 0) := by
  intro u hu
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_gt_atTop 0] with j hj
  have he := (S.cutoff (G j) j hj).sub_const (smoothVariance (Ψ j) S.κ j)
  rw [sub_self] at he
  exact he hu

end Ensemble
end Kawasaki.Auxiliary
