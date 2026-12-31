import Kawasaki.PhysicalIntegrated

/-! The Fourier model of torus distributions. Its topology is induced by all smooth tests, using the periodic lift to the plane. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki

def modeBox (n : ℕ) : Set Spectrum :=
  {u | ∀ k, ‖u k‖ ≤ (n:ℝ)*(1+freqLen k)^n}

theorem modeBox_closed (n : ℕ) : IsClosed (modeBox n) := by
  unfold modeBox
  rw [setOf_forall]
  exact isClosed_iInter fun k => isClosed_le (continuous_apply k).norm continuous_const

structure TorusDist where
  modes : Spectrum
  growth : ∃ n, modes ∈ modeBox n

namespace TorusDist

abbrev Test := {f : C(Torus,ℂ) // SmoothT f}
def action (u : TorusDist) (f : Test) := pairT u.modes (fourierT f.1)

instance : TopologicalSpace TorusDist := TopologicalSpace.induced action inferInstance
instance : MeasurableSpace TorusDist := borel TorusDist
instance : BorelSpace TorusDist := ⟨rfl⟩

theorem modes_inj : Function.Injective modes := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  change x = y at h
  subst y
  rfl

theorem action_cont (f : Test) : Continuous (fun u : TorusDist => u.action f) :=
  (continuous_apply f).comp (continuous_induced_dom (f := action))

theorem mode (u : TorusDist) (k : Frequency) :
    u.action ⟨charT (-k),charT_smooth _⟩ = u.modes k := by
  change ∑' j, u.modes (-j) * fourierT (charT (-k)) j = _
  rw [tsum_eq_single (-k)]
  · rw [fourierT,charT_orthogonal,if_pos rfl,neg_neg,mul_one]
  · intro j hj
    rw [fourierT,charT_orthogonal,if_neg (Ne.symm hj),mul_zero]

theorem modes_cont : Continuous modes := by
  apply continuous_pi
  intro k
  simpa only [mode] using action_cont ⟨charT (-k),charT_smooth _⟩

theorem summable (u : TorusDist) (f : Test) :
    Summable (fun k => u.modes (-k) * fourierT f.1 k) := by
  obtain ⟨n,h⟩ := u.growth
  apply Summable.of_norm
  refine ((f.2.rapid.weighted n).mul_left (n:ℝ)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro k
  have hb := h (-k)
  rw [freqLen_neg] at hb
  rw [norm_mul,rpow_natCast,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end TorusDist

end Kawasaki

