import Kawasaki.EnergyAdaptive

/-! Translating by a countably valued choice made at the left endpoint. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {l h u : Window T} {Q : Measure (Noise T)} {w v : Noise T}
    {D E : Type} {F : Noise T → D} {G : Noise T → E} {R K : ℝ}
namespace Decision
variable (d : Decision Q l R)

theorem preserve (hl : l ≤ h) (hF : Past Q l F) :
    ∀ᵐ w ∂Q, F (w+d.drift h w) = F w := by
  filter_upwards [ae_all_iff.mpr fun i => hF l h le_rfl hl _ (d.sparse i)] with w hw
  exact hw (d.idx w)

theorem translate (hQ : Wiener T σ Q) (hσ : 0 < σ) (hl : l ≤ h) :
    Weighted Q id (fun w => w + d.drift h w) (d.likelihood σ h) := by
  intro f hf
  let S (i : ℕ) := {w | d.idx w = i}
  have hm (i) : MeasurableSet (S i) := measurableSet_eq_fun d.meas measurable_const
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hne
    exact Set.disjoint_left.mpr fun _ (h₁ : _ = i) (h₂ : _ = j) => hne (h₁.symm.trans h₂)
  have hu : ⋃ i, S i = univ := eq_univ_of_forall fun w => mem_iUnion.mpr ⟨d.idx w,rfl⟩
  have hh (g : Noise T → ℝ≥0∞) : (∫⁻ w, g w ∂Q) = ∑' i, ∫⁻ w in S i, g w ∂Q := by
    rw [← lintegral_iUnion hm hd,hu,Measure.restrict_univ]
  simp only [id_eq]
  rw [hh,hh f]
  apply tsum_congr
  intro i
  rw [← lintegral_indicator (hm i),← lintegral_indicator (hm i)]
  refine Eq.trans (lintegral_congr_ae ?_)
    (hQ.translate hσ (d.sparse i) hl _ (hf.indicator (hm i)))
  filter_upwards [d.past _ _ le_rfl hl _ (d.sparse i)] with w hw
  have he : w + pulse T l h (d.coeff i) ∈ S i ↔ w ∈ S i := by simp [S,hw]
  by_cases hx : w ∈ S i
  · rw [indicator_of_mem hx,indicator_of_mem (he.mpr hx)]
    have hi : d.idx w = i := hx
    simp only [likelihood,value,drift,hi]
  rw [indicator_of_notMem hx,indicator_of_notMem (mt he.mp hx),mul_zero]

def twice : Decision Q l (2*R) where
  idx := d.idx
  coeff i := (2 : ℝ) • d.coeff i
  meas := d.meas
  past := d.past
  sparse i := (d.sparse i).smul _
  bound i := by rw [norm_smul,Real.norm_of_nonneg (by norm_num)]; gcongr; exact d.bound i

theorem squared (σ : ℝ) (h : Window T) (w : Noise T) :
    (d.likelihood σ h w)^2 =
      ENNReal.ofReal (exp ((h.val-l.val)*‖d.value w‖^2/σ)) * d.twice.likelihood σ h w :=
  bill_square (d.sparse (d.idx w)) _ _ _ _

end Decision

end Kawasaki.Energy

