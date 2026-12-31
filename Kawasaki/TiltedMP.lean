import Kawasaki.EntropyWick

/-! §8 th:nonequilibrium-limits. The tilted martingale identities
are obtained anew from microscopic identities under the tilted laws. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ η : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {D ν A χ : ℝ} {φ : ℕ → ℕ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : FieldVersions H W}

namespace Equilibrium
variable {π : ∀ n, ProbabilityMeasure (Config (Grid (size n)))}
    {ℓ : ∀ n, ((K n).gridHeat (β n) ha b).Schedule}
    (hπ : ∀ n, InitialChange (μ n) (η n) (X n 0) (π n))

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem ObservedLimit.chain (hl : ObservedLimit hx η d φ P Y)
    (hz : ∀ n, Chain (ℓ n) (η n) (forwardPath (X n))) (hr : ∀ n, (ℓ n).Runs 0)
    (hs : 0 < s) (hT : 0 ≤ T) :
    ChainLimit (Ω := fun n => Ω (φ n)) (Y := Y.state hs) (fun n => hz (φ n))
      (observedField H (-s) (size := size ∘ φ) (fun n => K (φ n)) d b)
      P (fun t => Y.measurable hs (max 0 t))
      (fun w => (Y.state_cont hs w).continuousOn) T := by
  refine ⟨hT,fun n => hr (φ n),fun r h => ?_,?_⟩
  · simp only [FieldVersions.state,max_eq_left h,max_self]
  have he : continuousWindow (Y.state hs) (fun w => (Y.state_cont hs w).continuousOn) T =
      Y.path hs T := by
    funext w
    exact DPath.ext fun t => congrFun (Y.state_eq hs t.property.1) w
  have he' (n) : (hz n).window T (observedField H (-s) K d b n) = (hx n).fieldPath H d s T := by
    funext w
    exact DPath.ext fun t => congrArg (observedField H (-s) K d b n)
      (congrFun (forward_eq (X n) t.property.1) w)
  rw [he]
  exact (show (fun n => (hz (φ n)).window T (observedField H (-s) K d b (φ n))) =
    (fun n => (hx (φ n)).fieldPath H d s T) from funext fun n => he' (φ n)) ▸
    (hl s hs T hT)

namespace TwoLaws
variable (hl : TwoLaws hx η d φ P Q Y) (he : BoundedEntropy η μ)
include hl he

theorem finite : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top (he.subseq φ).finite hl.entropy

include hπ in
theorem solution {M : ℝ} {U V : WickMap H} (hs : StationarySolution Q Y M a d ν A χ U V)
    (hd : 0 < d) (hb : b < 1) (hn : Tendsto size atTop atTop)
    (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant)
    (hc : ∀ T, 0 ≤ T → LatticeBracket μ X K β ha d b T)
    (hu : ∀ T, 0 ≤ T → LatticeDrift μ X K β ha ρ (wickScale a d ν) d b ν A χ T) :
    FieldSolution P Y M a d ν A χ U V := by
  have hfin := hl.finite he
  refine ⟨hs.adapted,hl.ac.ae_le hs.mass,fun h => ?_,fun T hT => ?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hs.wick h
    exact ⟨h₁,h₂,h₃.entropy hfin,h₄.entropy hfin⟩
  choose l hr hz using fun n => (hx n).chain.change_initial (fun _ _ => rfl) (hπ n)
  have hφ := hl.sub.tendsto_atTop
  exact field_mp (size := size ∘ φ) (K := fun n => K (φ n)) (β := β ∘ φ)
    (hl.tilted.chain hz hr zero_lt_one hT) hd hb (hn.comp hφ) (hφ.eventually hk)
    (((hc T hT).entropy he).subseq hφ) (((hu T hT).entropy he).subseq hφ)
    (hs.remove hfin hT)

end TwoLaws
end Equilibrium
end Kawasaki
