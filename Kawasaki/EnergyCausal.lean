import Kawasaki.EnergyNext

/-! Solutions with the same start agree up to any time on which the drivers agree. -/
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
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {M D₀ ν A χ : ℝ} {x y z : Phase}
  {G₀ : Chart H M D₀ ν A χ T} {N : Net} {S : Schedule Q σ R l}

theorem Chart.causal (G : Chart H M D₀ ν A χ T) (hw : G.validKey x w) (hv : G.validKey x v)
    (hs : SameBefore l w v) :
    G.traceAt x w l = G.traceAt x v l := by
  obtain ⟨K,hK⟩ := (G.eventual_good hw).exists
  have ha := (G.anchor hK).prefix l.property
  have hb := (G.plain hw hw le_rfl).prefix G.seq l.property.2
  have hc : Driven ν A χ M D₀ l G.φ (G.raw x w) (G.cube x w) (G.raw x v) (G.cube x v)
      0 (‖x‖^2) := by
    refine ⟨(G.ready hv).prefix G.seq l.property.2,?_,MemLp.zero,
      by rw [G.initial hv],by rw [action_zero]; exact sq_nonneg _⟩
    intro i r hr
    let t : Window T := ⟨r,hr.1,hr.2.trans l.property.2⟩
    have he := (G.observe hv i t).trans
      ((hs i t hr.2).symm.trans (G.observe hw i t).symm)
    change obs ν A χ i _ _ t.val - obs ν A χ i _ _ t.val = _
    rw [he,sub_self]
    simp
  have he := ha.prefix_bound hb hc (right_mem_Icc.mpr l.property.1)
  rw [G.initial hw,G.initial hv,sub_self,sub_zero,action_zero,norm_zero,zero_pow (by decide),
    add_zero,mul_zero] at he
  rw [G.trace_eq,G.trace_eq]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_sq_le_sq (he.trans (sq_nonneg _)) le_rfl) (norm_nonneg _)))

theorem Schedule.valid (S : Schedule Q σ R l) (hx : ∀ᵐ w ∂Q, G₀.validKey x w) :
    ∀ᵐ w ∂Q, G₀.validKey x (S.apply w) :=
  ae_of_ae_map S.meas.aemeasurable (S.ac.ae_le hx)

theorem Chart.past_trace (G : Chart H M D₀ ν A χ T)
    (hQ : Wiener T σ Q) (hσ : 0 < σ) {U : Noise T → Noise T} (hU : Past Q l U) (hu : ∀ᵐ w ∂Q, G.validKey x (w+U w)) :
    Past Q l (fun w => G.traceAt x (w+U w) l) := by
  intro a b ha hb p hp
  have hg := ae_of_ae_map (noise_add_meas _).aemeasurable ((hQ.pulse_ac hσ hp hb).ae_le hu)
  filter_upwards [hg,hu,hU a b ha hb p hp] with w hv hw he
  apply G.causal hv hw
  rw [he,add_right_comm]
  intro i r hr
  exact ((same_pulse p hb (w+U w)).earlier ha i r hr).symm

theorem Schedule.past_trace (S : Schedule Q σ R l)
    (hQ : Wiener T σ Q) (hσ : 0 < σ) (hx : ∀ᵐ w ∂Q, G₀.validKey x w) :
    Past Q l (fun w => G₀.traceAt x (S.apply w) l) :=
  G₀.past_trace hQ hσ S.pu (S.valid hx)

end Kawasaki.Energy

