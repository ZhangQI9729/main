import Kawasaki.Relaxation
import Kawasaki.RefreshUpdate
import Kawasaki.AuxSpin
import Kawasaki.StaticBounds

/-! Stationary decomposition on each finite grid. The continuous
remainder is the bounded response to the nonlinear forcing
in each nonconstant Fourier mode. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
    {h : Chain (K.auxStationary β hQ m hm hp) μ X}

def force (K : Kac (Grid N)) (β θ Q δ : ℝ) (σ : Config (Grid N)) (x : Grid N) :=
  Q/δ * (K.auxTarget β σ x - spinMean σ - θ*field K σ x + K.auxError β σ x)

theorem force_center (K : Kac (Grid N)) (β θ Q δ : ℝ) (hs : |spinMean σ| < 1) :
    ∑ x, force K β θ Q δ σ x = 0 := by
  have hn : (Fintype.card (Grid N):ℝ) ≠ 0 := by positivity
  simp only [force,← mul_sum,sum_add_distrib,sum_sub_distrib,K.auxTarget_sum β σ hs,
    K.auxError_sum,field_center,mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul,
    spinMean,mul_div_cancel₀ _ hn,mag_real,sub_self]

def velocity (K : Kac (Grid N)) (β θ Q δ : ℝ) (σ : Config (Grid N)) (y : Grid N → ℝ) :=
  relax K Q θ y + K.apply (force K β θ Q δ σ)

def component (K : Kac (Grid N)) (β θ Q δ : ℝ) (j : Directions N) (σ : Config (Grid N)) :=
  expandGrid (K.apply (force K β θ Q δ σ)) j

def remainder (K : Kac (Grid N)) (β θ Q δ : ℝ) (X : ℝ → Ω → Config (Grid N)) (t : ℝ) (w : Ω) :=
  synthesize N (responses X (decay K Q θ) (component K β θ Q δ) t w)

omit mΩ in
theorem remainder_center (K : Kac (Grid N)) (β θ Q δ : ℝ) (X : ℝ → Ω → Config (Grid N))
    (t : ℝ) (w : Ω) : ∑ x, remainder K β θ Q δ X t w x = 0 := synthesize_center _

theorem component_velocity (hk : K.TranslationInvariant) (β θ Q δ : ℝ) (hs : |spinMean σ| < 1)
    (v : Directions N → ℝ) :
    synthesize N (velocities (decay K Q θ) (component K β θ Q δ) σ v) =
      velocity K β θ Q δ σ (synthesize N v) := by
  change synthesize N (expandGrid (K.apply (force K β θ Q δ σ)) -
    (fun j => decay K Q θ j * v j)) = _
  rw [map_sub,relaxation hk,synthesis (by rw [apply_total,force_center _ _ _ _ _ hs]),
    sub_neg_eq_add,add_comm,velocity]

theorem driven (h : Chain (K.auxStationary β hQ m hm hp) μ X)
    (hk : K.TranslationInvariant) (hd : Stable K Q θ)
    (hs : |(m:ℝ)/Fintype.card (Grid N)| < 1) (δ : ℝ) :
    Driven h (remainder K β θ Q δ X) (velocity K β θ Q δ) := by
  apply (h.driven hd.positive (component K β θ Q δ)).linear (synthesize N)
  filter_upwards [Kac.stationary_sector (k := K) (β := β) h (fun _ => rfl) hm hp] with w hw t
  exact component_velocity hk _ _ _ _ (by rw [spinMean,(hw t).1]; exact hs) _

def fluct (K : Kac (Grid N)) (δ : ℝ) (σ : Config (Grid N)) (y : Grid N → ℝ) (x : Grid N) :=
  field K σ x / δ - y x

theorem fluct_center (K : Kac (Grid N)) (δ : ℝ) (σ : Config (Grid N)) (hy : ∑ x, y x = 0) :
    ∑ x, fluct K δ σ y x = 0 := by
  simp only [fluct,sum_sub_distrib,← sum_div,field_center,zero_div,hy,sub_self]

theorem decomposition (K : Kac (Grid N)) (δ : ℝ) (σ : Config (Grid N)) (y : Grid N → ℝ)
    (x : Grid N) : K.rescaled δ σ x = y x + (spinMean σ/δ + fluct K δ σ y x) := by
  unfold Kac.rescaled fluct field
  ring

end Kawasaki.Auxiliary
