import Kawasaki.EntropyFamily

/-! Uniform bracket and nested drift estimates for the heat-bath
chain started with a different law. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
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

theorem JumpSystem.forward_occupation {S U : Type} (Z : ℝ → U → S)
    (f : S → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    occupation (forwardPath Z) f 0 t = occupation Z f 0 t := by
  funext w
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  exact congrArg f (congrFun (forward_eq Z hr.1) w)

variable (he : BoundedEntropy η μ)
include he

theorem LatticeDrift.entropy (hu : LatticeDrift μ X K β ha ρ D d b ν A χ T) :
    LatticeDrift η (fun n => forwardPath (X n)) K β ha ρ D d b ν A χ T := by
  intro p δ hδ
  let Z (i : ℕ × ℕ) := (K i.2).generatorError ρ D (β i.2) ha d b ν A χ p.support p.z i.1
  have ht := he.transfer Prod.snd (fun i : ℕ × ℕ =>
    {w | δ < peak (occupation (X i.2) (Z i) 0) 0 T w}) (hu p δ hδ)
  apply ht.congr
  intro i
  apply congrArg (η i.2).real
  ext w
  change δ < peak _ _ _ _ ↔ δ < peak _ _ _ _
  exact iff_of_eq (congrArg (δ < ·) (peak_congr fun t h =>
    congrFun (forward_occupation (X i.2) (Z i) h.1).symm w))

theorem LatticeBracket.entropy (hc : LatticeBracket μ X K β ha d b T) :
    LatticeBracket η (fun n => forwardPath (X n)) K β ha d b T := by
  intro p q δ hδ
  have hB : bracketArray (heatArray K β ha b) (fun n => forwardPath (X n))
        (p.grid K d b) (q.grid K d b) =
      bracketArray (heatArray K β ha b) X (p.grid K d b) (q.grid K d b) := by
    funext n t
    exact forward_occupation _ _ (le_max_left _ _)
  rw [hB]
  exact he.transfer id (fun n => discrepancy T δ
    (bracketArray (heatArray K β ha b) X (p.grid K d b) (q.grid K d b) n)
    (fun t _ => t*p.energy q a d)) (hc p q δ hδ)

end Kawasaki
