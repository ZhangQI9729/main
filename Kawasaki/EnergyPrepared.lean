import Kawasaki.EnergyTrace

/-! Extract the energy estimates and the pointwise versions simultaneously. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}

theorem square_control (χ : ℝ)
    (he : Tendsto (fun j => ∫ t, ‖wickAt D 2 (φ j) (x t)‖^8 ∂timeLaw T) atTop (𝓝 K)) :
    SquareControl χ D T φ x := by
  by_cases hc : χ = 0
  · exact ⟨0,by simp [powerSize,hc]⟩
  have hu := ((he.const_mul (quadCost^8)).eventually
    (gt_mem_nhds (show quadCost^8*K < quadCost^8*K+1 by linarith)))
  refine ⟨quadCost^8*K+1,hu.mono fun j hj => ?_⟩
  simp only [powerSize,if_neg hc,mul_pow,integral_const_mul]
  exact le_of_lt hj

variable {W : Type} [mW : MeasurableSpace W] {P : Measure W}
    {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W}
    {F V : W × ℝ → Rough H}

def cubeChoice (χ : ℝ) (V : W × ℝ → Rough H) (w : W) : ℝ → Rough H :=
  if χ = 0 then 0 else fun t => V (w,t)

theorem ready_extract [IsProbabilityMeasure P] (h : WindowSolution P 𝓕 Y M a d ν A χ T F V) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Prepared P Y F V T (wickScale a d ν) χ (φ ∘ ψ) ∧
      ∀ᵐ w ∂P, Ready M (wickScale a d ν) χ T (φ ∘ ψ) (trace Y w) (cubeChoice χ V w) := by
  by_cases hc : χ = 0
  · subst χ
    exact ⟨id,strictMono_id,fun h => (h rfl).elim,h.mass.mono fun w hw => by
      rw [cubeChoice,if_pos rfl]; exact Ready.linear (trace_cont _ _) hw⟩
  obtain ⟨ha,hb⟩ := h.wick hc
  obtain ⟨p,hp,he⟩ := h.prepare hφ
  obtain ⟨q,hq,hs⟩ := extract_time ha (hφ.comp hp)
  obtain ⟨r,hr,ht⟩ := extract_time hb ((hφ.comp hp).comp hq)
  have hpr := he.extract (hq.comp hr)
  refine ⟨p ∘ q ∘ r,hp.comp (hq.comp hr),hpr,?_⟩
  filter_upwards [hs,ht,hpr hc,h.mass] with w hw ht' hv hm
  rw [cubeChoice,if_neg hc]
  refine ⟨hv.cont,hm,hv.cube,?_,square_control χ (hw.1.comp hr.tendsto_atTop),
    residue_limit (hφ.comp (hp.comp (hq.comp hr))) hv.cont hv.cube (fun _ => ht'.2)⟩
  filter_upwards [hv.point,ae_restrict_mem measurableSet_Ioc] with t hp ht
  exact hp.real (hm t (Ioc_subset_Icc_self ht)).2

end Kawasaki.Energy

