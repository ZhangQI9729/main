import Kawasaki.EnergyPulsePath

/-! Quasi-invariance and the second-moment identity for the pulse likelihood. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
open BrownianTimes
variable {S : Finset (Window T)} {u : Window T}
variable {l h : Window T} {Q : Measure (Noise T)} {w v : Noise T}

theorem noise_add_meas (v : Noise T) : Measurable (fun w => w + v) :=
  measurable_id.add measurable_const

theorem Wiener.translate (hQ : Wiener T σ Q) (hσ : 0 < σ) (hp : Sparse p) (hl : l ≤ h) :
    Weighted Q id (fun w => w + pulse T l h p) (bill σ p l h) := by
  obtain ⟨_,_,_,_,_,_,ht,hb,rfl⟩ := hQ
  intro f hf
  have hm := noisePath_meas ht hb
  simp only [id_eq]
  erw [lintegral_map ((bill_meas hp σ l h).mul (hf.comp (noise_add_meas _))) hm,
    lintegral_map hf hm]
  exact noise_pulse hb hσ hp ht hl f hf

theorem Wiener.pulse_ac (hQ : Wiener T σ Q) (hσ : 0 < σ) (hp : Sparse p) (hl : l ≤ h) :
    Q.map (fun w => w + pulse T l h p) ≪ Q := by
  have he := (hQ.translate hσ hp hl).ac measurable_id (noise_add_meas _) (bill_meas hp _ _ _)
    (fun _ => (bill_pos _ _ _ _ _).ne')
  rwa [Measure.map_id] at he

theorem bill_square (hp : Sparse p) (σ : ℝ) (l h : Window T) (w : Noise T) :
    (bill σ p l h w)^2 =
      ENNReal.ofReal (exp ((h.val-l.val)*‖p‖^2/σ)) * bill σ ((2:ℝ) • p) l h w := by
  simp only [bill,weightStep,densityStep,score_smul hp,norm_smul,norm_eq_abs,
    abs_of_pos (show (0:ℝ)<2 by norm_num),sq]
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add]
  congr 2; ring

theorem pulse_before (p : Phase) (l h : Window T) (hl : l ≤ h) (i : RealMode)
    {r : Window T} (hr : r ≤ l) : pulse T l h p i r = 0 := by
  rw [pulse_eval,spanTime,min_eq_right (show r.val ≤ l.val from hr),
    min_eq_right (show r.val ≤ h.val from hr.trans hl),sub_self,push_zero]; rfl

def SameBefore (l : Window T) (w v : Noise T) :=
  ∀ i, ∀ r ≤ l, w i r = v i r

theorem same_pulse (p : Phase) (hl : l ≤ h) (w : Noise T) :
    SameBefore l w (w + pulse T l h p) := by
  intro i r hr
  simp only [Pi.add_apply,ContinuousMap.add_apply,pulse_before p l h hl i hr,add_zero]

theorem SameBefore.bill_eq (hs : SameBefore h w v) (hl : l ≤ h) (σ : ℝ) (p : Phase) :
    bill σ p l h w = bill σ p l h v := by
  apply congrArg (weightStep σ p _)
  exact funext fun i => congrArg₂ (· - ·) (hs i _ le_rfl) (hs i _ hl)

end Kawasaki.Energy

