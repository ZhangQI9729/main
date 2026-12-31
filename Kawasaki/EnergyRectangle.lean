import Kawasaki.EnergyRandomCost

/-! Time integral of the pulse and the cost of a bounded control. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {l h u : Window T} {Q : Measure (Noise T)} {w v : Noise T}
    {D E : Type} {F : Noise T → D} {G : Noise T → E} {R K : ℝ}
open Comparison
variable {b₁ b₂ : ℝ → Phase} {v₁ v₂ : Noise T}

def rectangle (l h : Window T) (p : Phase) : ℝ → Phase :=
  (Ioc l.val h.val).indicator (fun _ => p)

theorem rect_lp (l h : Window T) (p : Phase) : MemLp (rectangle l h p) 2 (timeLaw T) :=
  (memLp_const _).indicator measurableSet_Ioc

theorem rect_integral (hl : l ≤ h) (p : Phase) (t : Window T) (i : RealMode) :
    (∫ s, √(rate i)*rectangle l h p s i ∂timeLaw t) = pulse T l h p i t := by
  have he : (fun s => √(rate i)*rectangle l h p s i) =
      (Ioc l.val h.val).indicator (fun _ => √(rate i)*p i) := by
    funext s
    by_cases hs : s ∈ Ioc l.val h.val <;> simp [rectangle,hs]
  rw [he,integral_indicator measurableSet_Ioc,timeLaw,Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc,max_eq_left l.property.1,setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,
    pulse_eval,push,spanTime]
  have hg : l.val ≤ h.val := hl
  rcases le_total l.val t.val with ht|ht
  · rw [min_eq_left ht,max_eq_left (sub_nonneg.mpr (le_min hg ht)),mul_assoc]
  rw [min_eq_right ht,min_eq_right (ht.trans hg),max_eq_right (sub_nonpos.mpr ht)]
  simp

theorem Adds.add_rect (h₀ : Adds w (w+v) b₁) (hb : MemLp b₁ 2 (timeLaw T))
    (hl : l ≤ h) (p : Phase) :
    Adds w (w+(v+pulse T l h p)) (b₁+rectangle l h p) := by
  intro i r
  have hh : (∫ s, √(rate i)*(b₁+rectangle l h p) s i ∂timeLaw r) =
      (∫ s, √(rate i)*b₁ s i ∂timeLaw r) + ∫ s, √(rate i)*rectangle l h p s i ∂timeLaw r := by
    simp only [Pi.add_apply,lp.coeFn_add,mul_add]
    exact integral_add (signal_int (hb.mono_measure (time_le r.property.2)) i)
      (signal_int ((rect_lp _ _ _).mono_measure (time_le r.property.2)) i)
  rw [hh,rect_integral hl,← h₀]
  simp only [Pi.add_apply,ContinuousMap.add_apply]
  ring

theorem time_const (ht : 0 ≤ t) (c : ℝ) : (∫ _ : ℝ, c ∂timeLaw t) = t*c := by
  rw [timeLaw,setIntegral_const,Real.volume_real_Ioc_of_le ht,sub_zero,smul_eq_mul]

theorem action_le (ht : 0 ≤ t) (hb : MemLp b₁ 2 (timeLaw t))
    (hk : ∀ s ∈ Ioc 0 t, ‖b₁ s‖ ≤ K) : action t b₁ ≤ t*K^2 := by
  rw [← time_const ht]
  apply integral_mono_ae (action_int hb) (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact pow_le_pow_left₀ (norm_nonneg _) (hk s hs) _

end Kawasaki.Energy

