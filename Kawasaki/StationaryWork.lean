import Kawasaki.EnergyAbsorption

/-! The generator tested against the normalized p-th power of the
continuous component has expectation zero under the stationary law. -/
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

omit [IsProbabilityMeasure P] in
theorem Steady.test (h : Steady K β θ Q δ m P)
    (F : (Grid N → ℝ) → ℝ) (G : State N → ℝ) (hF : ContDiff ℝ 1 F)
    (hG : Continuous G) (h' : ∀ σ y, HasDerivAt
      (fun t => F (direction y (velocity K β θ Q δ σ y) t)) (G (σ,y)) 0) :
    (∫ w, G w ∂P) = 0 := by
  have he := h.generator (fun y _ => F y) G
    (contDiff_pi.mpr fun _ => hF) hG.measurable h'
  simpa only [Kac.auxGenerator,sub_self,mul_zero,sum_const_zero,add_zero] using he

theorem work_cont (K : Kac (Grid N)) (β Q δ : ℝ) (p : ℕ) : Continuous (work K β Q δ p) := by
  unfold work av
  apply continuous_const.mul
  exact continuous_finset_sum _ fun i _ =>
    (((continuous_apply i).comp continuous_snd).pow _).mul
      ((continuous_apply i).comp (velocity_cont K β 1 Q δ))

theorem av_power_deriv (hp : 0 < p) (y z : Grid N → ℝ) :
    HasDerivAt (fun t => av (fun i => (direction y z t i)^p / p))
      (av (fun i => y i^(p-1)*z i)) 0 := by
  unfold av
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  convert ((((hasDerivAt_id' (0:ℝ)).mul_const (z i)).const_add (y i)).pow p).div_const (p:ℝ)
    using 1
  have hp' : (p:ℝ) ≠ 0 := by positivity
  simp only [zero_mul,add_zero,one_mul]
  field_simp

omit [IsProbabilityMeasure P] in
theorem Steady.work (h : Steady K β 1 Q δ m P) (hp : 0 < p) :
    (∫ w, work K β Q δ p w ∂P) = 0 :=
  h.test (fun y => av (fun i => (y i)^p/p)) _ (by unfold av; fun_prop)
    (work_cont K β Q δ p) (fun _ _ => av_power_deriv hp _ _)

omit [IsProbabilityMeasure P] in
theorem work_upper {A a : ℝ} {F G X : State N → ℝ}
    (hG : Integrable G P) (he : (∫ w, G w ∂P) = 0) (ha : 0 < a)
    (hb : ∀ᵐ w ∂P, G w+a*F w ≤ X w) (hx : Upper P X A) :
    Upper P F (a⁻¹*A) := by
  have hh := Upper.of_integral hG.neg
    (by simp only [Pi.neg_apply,integral_neg,he,neg_zero,le_refl] : (∫ w, (-G) w ∂P) ≤ 0)
  apply (((hx.add hh).scale (inv_pos.mpr ha).le)).mono _ (by rw [add_zero])
  exact hb.mono fun w hw => (le_inv_mul_iff₀ ha).mpr (by rw [Pi.neg_apply]; linarith)

end Kawasaki.Auxiliary
