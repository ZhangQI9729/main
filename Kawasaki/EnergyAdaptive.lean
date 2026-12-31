import Kawasaki.EnergyPulseLaw

/-! Predictability tested by invariance under translations of future increments. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {l h u : Window T} {Q : Measure (Noise T)} {w v : Noise T}
    {D E : Type} {F : Noise T → D} {G : Noise T → E} {R K : ℝ}

def Past (Q : Measure (Noise T)) (l : Window T) (F : Noise T → D) :=
  ∀ (u h : Window T), l ≤ u → u ≤ h → ∀ p, Sparse p →
    ∀ᵐ w ∂Q, F (w + pulse T u h p) = F w

theorem Past.later (hF : Past Q l F) (hl : l ≤ h) : Past Q h F :=
  fun _ _ hu => hF _ _ (hl.trans hu)

theorem Past.comp (hF : Past Q l F) (g : D → E) : Past Q l (g ∘ F) :=
  fun _ _ hu ht _ hp => (hF _ _ hu ht _ hp).mono fun _ hw => congrArg g hw

theorem Past.pair (hF : Past Q l F) (hG : Past Q l G) :
    Past Q l (fun w => (F w,G w)) :=
  fun _ _ hu ht _ hp => ((hF _ _ hu ht _ hp).and (hG _ _ hu ht _ hp)).mono
    fun _ hw => Prod.ext hw.1 hw.2

theorem Past.const (Q : Measure (Noise T)) (l : Window T) (d : D) : Past Q l (fun _ => d) :=
  fun _ _ _ _ _ _ => ae_of_all _ fun _ => rfl

theorem SameBefore.earlier (hs : SameBefore h w v) (hl : l ≤ h) : SameBefore l w v :=
  fun i _ hr => hs i _ (hr.trans hl)

theorem past_bill (Q : Measure (Noise T)) (hl : l ≤ h) (σ : ℝ) (p : Phase) :
    Past Q h (bill σ p l h) := by
  intro u t hu ht q _
  exact ae_of_all _ fun w => (((same_pulse q ht w).earlier hu).bill_eq hl σ p).symm

structure Decision (Q : Measure (Noise T)) (l : Window T) (R : ℝ) where
  idx : Noise T → ℕ
  coeff : ℕ → Phase
  meas : Measurable idx
  past : Past Q l idx
  sparse : ∀ n, Sparse (coeff n)
  bound : ∀ n, ‖coeff n‖ ≤ R

theorem meas_index [MeasurableSpace D] [MeasurableSpace E] {k : D → ℕ} (hk : Measurable k)
    {f : ℕ → D → E} (hf : ∀ i, Measurable (f i)) : Measurable (fun x => f (k x) x) := by
  have hm : Measurable (Function.uncurry f) := measurable_from_prod_countable_right hf
  exact hm.comp (hk.prodMk measurable_id)

namespace Decision
variable (d : Decision Q l R)

def value (w : Noise T) := d.coeff (d.idx w)
def likelihood (σ : ℝ) (h : Window T) (w : Noise T) := bill σ (d.value w) l h w
def drift (h : Window T) (w : Noise T) := pulse T l h (d.value w)

theorem value_meas : Measurable d.value := (measurable_of_countable d.coeff).comp d.meas

theorem drift_meas (h : Window T) : Measurable (d.drift h) :=
  (measurable_of_countable (fun i => pulse T l h (d.coeff i))).comp d.meas

theorem likelihood_meas (σ : ℝ) (h : Window T) : Measurable (d.likelihood σ h) :=
  meas_index d.meas (f := fun i => bill σ (d.coeff i) l h) fun i => bill_meas (d.sparse i) _ _ _

theorem past_drift (hl : l ≤ h) : Past Q h (d.drift h) :=
  (d.past.later hl).comp (fun i => pulse T l h (d.coeff i))

theorem past_likelihood (hl : l ≤ h) (σ : ℝ) : Past Q h (d.likelihood σ h) := by
  intro u t hu ht p hp
  filter_upwards [d.past u t (hl.trans hu) ht p hp] with w hw
  unfold likelihood value
  rw [hw]
  exact (((same_pulse p ht w).earlier hu).bill_eq hl σ _).symm

end Decision

end Kawasaki.Energy

