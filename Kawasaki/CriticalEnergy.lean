import Kawasaki.StationaryWork

/-! l:energyp. The uniform estimate for every even p ≥ 2, directly
from the invariant joint generator. No moment assumption on the
continuous component beyond the proved logarithmic bound is used. -/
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

namespace Ensemble
variable (S : Ensemble)

def charge (ρ : Plane → ℝ) (A : ℝ) (p n : ℕ) (w : State (S.size n)) :=
  energyPrice S.D S.r S.B A p (wickSize ρ (-(gain p/2)) (S.C n) (S.Zm n w))
    (S.δ n * S.sizeAt n w^(p+4))

theorem charge_bound (H : Cutoff ρ) (A : ℝ) (hp : 2 ≤ p) :
    Moments atTop S.P (S.charge ρ A p) := by
  have hx := (Moments.const (driftLoad S.D S.r A)).mul (S.shifted_size H (half_pos (gain_pos hp)))
  exact ((Moments.const (coercivity S.D p)).add (hx.mul
    (((Moments.const (2/coercivity S.D p)).mul hx).pow (degree p-1)))).add
      ((Moments.const (errorCost S.D S.r S.B p)).mul (S.loss (p+4)).moments)

theorem energy_bound (H : Cutoff ρ) (hp : Even p) (hp' : 2 ≤ p) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ n in atTop,
      Upper (S.P n) (fun w => total (S.K n) (S.Q n) p (S.Y n w)) U := by
  obtain ⟨L,hL,hs⟩ := S.shifts hp hp'
  obtain ⟨A,hA,ha⟩ := mixed_bound H hp' hL
  obtain ⟨U,hU,hu⟩ := S.charge_bound H A hp' 1 one_pos
  have hc := half_pos (coercivity_pos S.hD p)
  refine ⟨(coercivity S.D p/2)⁻¹*U,by positivity,?_⟩
  filter_upwards [S.scales,S.laws,hs,hu,S.hn.eventually (eventually_ge_atTop 16)] with
    n a h hs' hu' hn
  apply work_upper (h.int (work_cont _ _ _ _ _)) (h.work (by omega : 0 < p)) hc _
    (X := S.charge ρ A p n) (hu'.mono (ae_of_all _ fun w => by rw [pow_one]; apply le_abs_self) le_rfl)
  filter_upwards [h.sector,h.center] with w hm hy
  exact ha.energy hA hL H hn hp hp' a hs' hm hy

theorem energyp (H : Cutoff ρ) (hp : Even p) (hp' : 2 ≤ p) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ n in atTop,
      (∫ w, diss (S.K n) (S.Q n) p (S.Y n w) +
        momentGrid (S.Y n w) (p+2) ∂S.P n) ≤ U := by
  obtain ⟨U,hU,hu⟩ := S.energy_bound H hp hp'
  refine ⟨U,hU,?_⟩
  filter_upwards [hu,S.laws] with n he h
  exact (he.mono (ae_of_all _ fun _ => by unfold total Y; linarith) le_rfl).integral
    (h.int (by unfold Y diss bond momentGrid av Kac.apply; fun_prop))

end Ensemble
end Kawasaki.Auxiliary
