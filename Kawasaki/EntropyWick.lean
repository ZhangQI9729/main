import Kawasaki.TwoLaws

/-! §8 l:wick-transfer. The entire time interval is treated as
one random variable in the Bochner space. -/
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

theorem inMeasure_entropy {E : Type} [MetricSpace E] {U : ℕ → W → E} {V : W → E}
    (he : klDiv P Q ≠ ∞) (ht : TendstoInMeasure Q U atTop V) :
    TendstoInMeasure P U atTop V := by
  have hh : BoundedEntropy (Ω := fun _ => W) (fun _ => P) (fun _ => Q) :=
    ⟨klDiv P Q,he,fun _ => le_rfl⟩
  rw [tendstoInMeasure_iff_measureReal_dist] at ht ⊢
  exact fun ε hε => hh.transfer id (fun j => {w | ε ≤ dist (U j w) (V w)}) (ht ε hε)

theorem SolutionWick.entropy {F : WickMap H} {r : ℕ} (hw : SolutionWick Q Y D r F)
    (he : klDiv P Q ≠ ∞) : SolutionWick P Y D r F := by
  haveI : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
  intro T hT
  exact ⟨(klDiv_ne_top_iff.mp he).1.ae_le (hw T hT).1,inMeasure_entropy he (hw T hT).2⟩

variable {M : ℝ} {U V : WickMap H}

theorem StationarySolution.remove (h : StationarySolution Q Y M a d ν A χ U V)
    (he : klDiv P Q ≠ ∞) (hT : 0 ≤ T) :
    RemoveDrift P (Y.state zero_lt_one) (fun r w => V (Y.state zero_lt_one r w))
      (wickScale a d ν) ν A χ T := by
  by_cases hχ : χ = 0
  · rw [hχ]
    exact remove_linear _ _ _ _ _ _
  exact ((h.wick hχ).2.2.2.entropy he).removeDrift hT _ _ _

theorem StationarySolution.adapted_drift (h : StationarySolution Q Y M a d ν A χ U V)
    (he : klDiv P Q ≠ ∞) (hT : 0 ≤ T) (p : Probe) :
    ∃ B, AdaptedVersion P Y.history T (p.drift ν A χ (Y.state zero_lt_one)
      (fun t w => V (Y.state zero_lt_one t w))) B := by
  apply (h.remove he hT p).version _ (fun _ => integrated_start _ _)
  · exact fun j t ht => integrated_adapted (Y := Y.state zero_lt_one)
      (fun r => Y.measurable _ (max 0 r)) (fun w => (Y.state_cont _ w).continuousOn)
      (p.cut_cont _ _ _ _ _ _ j).measurable ht.1
  exact fun j => integrated_cont (Y := Y.state zero_lt_one)
    (fun w => (Y.state_cont _ w).continuousOn) (p.cut_cont _ _ _ _ _ _ j) hT

end Kawasaki
