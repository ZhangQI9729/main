import Kawasaki.RadiusWindow
import Kawasaki.JointMoments

/-! Joint moment comparison of real cutoff radii against the original smooth sequence. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

variable {b : Bool} {r : ℕ → ℝ}

theorem radius_cauchy (H : Cutoff ρ) (M : ℝ) (hD : 0 < D) (b : Bool)
    (hr : unitRadii r) (hs : 0 < s) (hm : m ≤ 4) :
    JointCauchy (Wick.reference M D) (radiusPair H (-s) D m b r) := by
  intro q hq
  obtain ⟨p,hp₁,hp₂⟩ := (tendsto_natCast_atTop_atTop.eventually
    ((eventually_gt_atTop q).and (eventually_gt_atTop (4/s)))).exists
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hp : 0 < p := by exact_mod_cast hq'.trans hp₁
  obtain ⟨l,_,hl⟩ := H.sampling
  have ht : 4 < s*(2*p:ℕ) := by
    push_cast
    linarith [(div_lt_iff₀ hs).mp hp₂]
  exact (radius_window H M hD b hr hp ht hm hl).cauchy hq' (by push_cast; linarith)

theorem tendsto_of_unitRadii {E : Type*} {l : Filter E} {f : ℝ → E}
    (h : ∀ r, unitRadii r → Tendsto (fun i => f (r i)) atTop l) : Tendsto f atTop l := by
  classical
  intro A hA
  have hh (i : ℕ) : ∃ t ∈ Icc (i:ℝ) (i+1), f t ∈ A →
      ∀ x ∈ Icc (i:ℝ) (i+1), f x ∈ A := by
    by_cases hu : ∀ x ∈ Icc (i:ℝ) (i+1), f x ∈ A
    · exact ⟨i,⟨le_rfl,by linarith⟩,fun _ => hu⟩
    push Not at hu
    obtain ⟨x,hx,hf⟩ := hu
    exact ⟨x,hx,fun he => (hf he).elim⟩
  choose r hr hp using hh
  have ht := (h r hr).eventually (show ∀ᶠ y in l, y ∈ A from hA)
  change ∀ᶠ x in atTop, f x ∈ A
  filter_upwards [tendsto_nat_floor_atTop.eventually ht,eventually_ge_atTop (0:ℝ)] with x hx hx'
  exact hp _ hx x ⟨Nat.floor_le hx',(Nat.lt_floor_add_one x).le⟩

end Chaos

end Kawasaki

