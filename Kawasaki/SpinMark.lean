import Kawasaki.ExchangeMark

/-! Spin martingales and oriented exchange marks. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki
open JumpSystem
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] {σ τ : Config I}

def spinMark (u : ℝ → Ω → I → ℝ) : Marked Ω (I × I) :=
  fun t w p => 2*(u t w p.2 - u t w p.1)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem spinMark_pred {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ m} {a : ℝ}
    {u : Marked Ω I} (hu : PredictableMark 𝓕 a u) : PredictableMark 𝓕 a (spinMark u) :=
  fun p => (Pred.const 2).mul ((hu p.2).sub (hu p.1))

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem spinMark_bound {u : Marked Ω I} {C : ℝ} (hu : MarkBound u C) : MarkBound (spinMark u) (4*C) := by
  intro t w p
  rw [spinMark,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith [abs_sub (u t w p.2) (u t w p.1),hu t w p.1,hu t w p.2]

omit [Nonempty I] in
theorem oriented_spin {p : I × I} (ho : Oriented σ τ p) (u : I → ℝ) :
    spinLinear u τ - spinLinear u σ = 2*(u p.2-u p.1) := by
  rw [← ho.2.2,spinLinear,spinLinear,exchange_linear,show spin σ p.1 = 1 by simp [spin,ho.1],
    show spin σ p.2 = -1 by simp [spin,ho.2.1]]
  ring

namespace Kac
variable (k : Kac I) (β : ℝ) {Q : ℝ} (hQ : 0 ≤ Q)

theorem spin_charge (σ : Config I) (u : I → ℝ) :
    (k.auxSystem β hQ).charge exchangeMark σ (fun p => 2*(u p.2-u p.1)) =
      (k.auxSystem β hQ).L (spinLinear u) σ := by
  simp only [charge,aux_intensity,L_apply]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  by_cases hx : σ x = true ∧ σ y = false
  · exact congrArg (Q*k.auxRate β σ x y * ·)
      (oriented_spin (p := (x,y)) ⟨hx.1,hx.2,rfl⟩ u).symm
  simp [auxSystem,k.auxRate_zero β σ x y hx]

theorem spin_charge_square (σ : Config I) (u : I → ℝ) :
    (k.auxSystem β hQ).charge exchangeMark σ (fun p => (2*(u p.2-u p.1))^2) =
      k.auxBracket β Q σ u := by
  simp only [charge,aux_intensity,auxBracket,Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

end Kac
namespace JumpSystem.Chain
variable {B : Type} [Fintype B] {S : Type} [Fintype S] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    (h : Chain ℓ μ X)

theorem pre_time (u t : ℝ) (w : Ω) :
    ∀ᵐ r ∂volume.restrict (Set.Ioc u t), h.leftState r w = X r w := by
  have he := ((h.regular w).finite_jumps u t).measure_zero volume
  have hh : ∀ᵐ r : ℝ, r ∉ {s ∈ Set.uIcc u t | h.leftState s w ≠ X s w} :=
    ae_iff.mpr (by simpa [leftState] using he)
  filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem measurableSet_Ioc] with r hr ht
  exact Classical.byContradiction fun hn => hr ⟨Set.Icc_subset_uIcc ⟨ht.1.le,ht.2⟩,hn⟩

end JumpSystem.Chain
end Kawasaki

