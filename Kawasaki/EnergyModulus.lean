import Kawasaki.EnergyEventTest

/-! Uniform modulus for bounded continuous tests, extended off the net. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction
variable {δ R ε : ℝ}
namespace Evolution
variable (E : Evolution H M D ν A χ σ T)

def modulus (K R : ℝ) := √(exp (T*R^2/σ)-1) + 2*E.Q.real (E.safe K)ᶜ

theorem modulus_net (hT : 0 < T) (hσ : 0 < σ) (hR : 0 < R)
    (hx : ∀ᵐ w ∂E.Q, E.G.validKey x w) (hy : ∀ᵐ w ∂E.Q, E.G.validKey y w)
    (hl : ‖x‖^2 ≤ L) (hl' : ‖y‖^2 ≤ L) (ha : T*R^2 ≤ L)
    (hm : exp (pairCost E.G.C ν χ K L)*(‖x-y‖/T)^2 < R^2)
    (f : Phase →ᵇ ℝ) (hb : ∀ z, ‖f z‖ ≤ 1) :
    |E.applyTest f x - E.applyTest f y| ≤ E.modulus K R := by
  obtain ⟨S,hS⟩ := E.near hT hσ hR hx hy hl hl' ha hm
  rw [abs_sub_comm,E.apply_eq,E.apply_eq]
  have hj := f.continuous.measurable.comp (E.finish_meas y)
  refine event_test (g := fun n w => f (E.finish y ((S n).apply w))) (E.safe_meas K)
    (f.continuous.measurable.comp (E.finish_meas x)) (fun n => hj.comp (S n).meas)
    (fun _ => hb _) (fun _ _ => hb _) ?_ (fun n => (S n).shift_test hj (fun _ => hb _))
  exact hS.mono fun _ hw hg => (f.continuous.tendsto _).comp (hw hg)

theorem modulus_all (hT : 0 < T) (hσ : 0 < σ) (hR : 0 < R)
    (hl : ‖x‖^2 < L) (hl' : ‖y‖^2 < L) (ha : T*R^2 ≤ L)
    (hm : exp (pairCost E.G.C ν χ K L)*(‖x-y‖/T)^2 < R^2)
    (f : Phase →ᵇ ℝ) (hb : ∀ z, ‖f z‖ ≤ 1) :
    |E.applyTest f x - E.applyTest f y| ≤ E.modulus K R := by
  have hx := E.N.close x
  have hy := E.N.close y
  apply le_of_tendsto ((((E.applyTest f).continuous.tendsto x).comp hx).sub
    (((E.applyTest f).continuous.tendsto y).comp hy)).abs
  have hd := ((((hx.sub hy).norm.div_const T).pow 2).const_mul (exp (pairCost E.G.C ν χ K L)))
  filter_upwards [(hx.norm.pow 2).eventually_lt_const hl,(hy.norm.pow 2).eventually_lt_const hl',
    hd.eventually_lt_const hm] with n hn hn' hd'
  exact E.modulus_net hT hσ hR (E.works.mono fun _ hw => hw (E.N.idx n x))
    (E.works.mono fun _ hw => hw (E.N.idx n y)) hn.le hn'.le ha hd' f hb

end Evolution

end Kawasaki.Energy

