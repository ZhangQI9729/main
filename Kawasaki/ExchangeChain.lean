import Kawasaki.LeftState
import Kawasaki.AuxApprox
import Kawasaki.Form
import Kawasaki.Canonical

/-! Realizations of both concrete generators, with the prescribed
Gibbs marginal at all times. -/
open MeasureTheory Finset
noncomputable section
namespace Kawasaki
open JumpSystem

namespace Kac
variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    (k : Kac I) (β : ℝ) (e : B → I × I)
    {α Q : ℝ} (hα : 0 < α) (hQ : 0 ≤ Q) (m : ℤ)
    (hm : |m| ≤ (Fintype.card I : ℤ)) (hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2])

def heatSystem (hα : 0 < α) : JumpSystem (Config I) B where
  dest σ b := exch (e b).1 (e b).2 σ
  rate σ b := k.rate β (e b).1 (e b).2 σ / α
  nonneg _ _ := div_nonneg (k.rate_pos _ _ _ _).le hα.le

theorem heatSystem_L (F : Config I → ℝ) :
    (k.heatSystem β e hα).L F = k.generator β e α F := by
  funext σ
  rw [JumpSystem.L_apply,generator,sum_div]
  simp only [heatSystem,div_mul_eq_mul_div]

theorem heatSystem_bracket (F G : Config I → ℝ) (σ : Config I) :
    (k.heatSystem β e hα).bracket F G σ =
    (∑ b, k.rate β (e b).1 (e b).2 σ *
      (F (exch (e b).1 (e b).2 σ) - F σ) * (G (exch (e b).1 (e b).2 σ) - G σ)) / α := by
  simp only [JumpSystem.bracket,heatSystem,div_mul_eq_mul_div,sum_div]

theorem heatSystem_symm : (k.heatSystem β e hα).Symmetric (k.gibbs β m) := by
  intro f g
  rw [heatSystem_L,heatSystem_L]
  exact k.reversible _ _ _ _ _ _

def heatStationary (hm : |m| ≤ (Fintype.card I : ℤ))
    (hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]) : (k.heatSystem β e hα).Schedule :=
  stationary (k.heatSystem_symm β e hα m) (k.gibbs_nonneg _ _) (k.gibbs_sum _ _ hm hp)

theorem heat_runs (a : ℝ) : (k.heatStationary β e hα m hm hp).Runs a := fun _ _ => rfl

variable [Nonempty I]

def auxSystem (hQ : 0 ≤ Q) : JumpSystem (Config I) (I × I) where
  dest σ b := exch b.1 b.2 σ
  rate σ b := Q*k.auxRate β σ b.1 b.2
  nonneg _ _ := mul_nonneg hQ (k.auxRate_nonneg _ _ _ _)

theorem auxSystem_L (F : Config I → ℝ) :
    (k.auxSystem β hQ).L F = k.auxGenerator β Q F := by
  funext σ
  rw [JumpSystem.L_apply,Fintype.sum_prod_type,auxGenerator]
  simp only [auxSystem,mul_sum,mul_assoc]

theorem auxSystem_symm : (k.auxSystem β hQ).Symmetric (k.gibbs β m) := by
  intro f g
  rw [auxSystem_L,auxSystem_L]
  exact k.aux_reversible _ _ _ _ _

theorem auxSystem_bracket (u : I → ℝ) (σ : Config I) :
    (k.auxSystem β hQ).bracket (spinLinear u) (spinLinear u) σ = k.auxBracket β Q σ u := by
  rw [JumpSystem.bracket_eq,auxSystem_L,auxSystem_L,Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,
    ← k.auxBracket_eq]
  rw [show spinLinear u * spinLinear u = (fun τ => spinLinear u τ ^ 2) by
    funext τ; rw [Pi.mul_apply,sq]]
  ring

def auxStationary (hm : |m| ≤ (Fintype.card I : ℤ))
    (hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]) : (k.auxSystem β hQ).Schedule :=
  stationary (k.auxSystem_symm β hQ m) (k.gibbs_nonneg _ _) (k.gibbs_sum _ _ hm hp)

theorem aux_runs (a : ℝ) : (k.auxStationary β hQ m hm hp).Runs a := fun _ _ => rfl

theorem exchange_realizations :
    ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
        (μ : Measure Ω) (μ' : Measure Ω') (X : ℝ → Ω → Config I) (Y : ℝ → Ω' → Config I),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure μ' ∧
      Chain (k.heatStationary β e hα m hm hp) μ X ∧ Chain (k.auxStationary β hQ m hm hp) μ' Y ∧
      ∀ (f : Config I → ℝ) (s t : ℝ),
        (∫ w, f (X s w) ∂μ) = ∫ σ, f σ ∂(k.canonical β m hm hp : Measure (Config I)) ∧
        (∫ w, f (Y t w) ∂μ') = ∫ σ, f σ ∂(k.canonical β m hm hp : Measure (Config I)) := by
  obtain ⟨Ω,mΩ,μ,X,hμ,h⟩ := chain_exists (k.heatStationary β e hα m hm hp)
  obtain ⟨Ω',mΩ',μ',Y,hμ',h'⟩ := chain_exists (k.auxStationary β hQ m hm hp)
  refine ⟨Ω,Ω',mΩ,mΩ',μ,μ',X,Y,hμ,hμ',h,h',fun f s t => ?_⟩
  rw [h.marginal s f,h'.marginal t f,k.canonical_integral]
  exact ⟨rfl,rfl⟩

end Kac
end Kawasaki
